import FO2PO.ProtectedWitnessQueries

/-! Two filtered queries for a protected incomparable target. -/

namespace FO2PO.ProtectedIncomparableQueries

open ProtectedWitnessQueries CutEncoding ModelPrep TreeRegisters TreeQueries TreeQueryCompiler OrbitPairs NormalForm

variable {l r k : Nat}

theorem not_includes_iff (p x : List Bool) (closed : Bool) :
    (¬ (Code.mk p closed).Includes x) ↔ treeLt p x ∨ (closed = false ∧ x = p) := by
  constructor
  · intro hn
    rcases treeLt_total x p with he | hl | hr
    · right
      refine ⟨?_, he⟩
      cases hc : closed
      · rfl
      · exact (hn (Or.inr ⟨hc, he⟩)).elim
    · exact (hn (Or.inl hl)).elim
    · exact Or.inl hr
  · intro h hc
    rcases h with hl | ⟨ho, he⟩
    · rcases hc with hg | ⟨_, he⟩
      · exact treeLt_irrefl _ (treeLt_trans hl hg)
      · rw [he] at hl
        exact treeLt_irrefl _ hl
    · rcases hc with hg | ⟨hc, _⟩
      · rw [he] at hg
        exact treeLt_irrefl _ hg
      · simp [ho] at hc

def earlierQuery (L : Layout l r k) (tagOf : Fin s → Fin l) (b : Fin l)
    (i : Fin k) (storage : Query s r) : Query s r :=
  { storage with
    scope := .side .before
    lower := false
    weak := fun p => !L.closed (tagOf p) (.lo i)
    value := L.register (.lo i)
    threshold := L.register (.lo i)
    mask := targetMask tagOf b }

def laterQuery (L : Layout l r k) (tagOf : Fin s → Fin l) (b : Fin l)
    (i : Fin k) (storage : Query s r) : Query s r :=
  { storage with
    scope := .side .after
    lower := true
    weak := fun p => L.closed (tagOf p) (.hi i)
    value := L.register (.lo i)
    threshold := L.register (.hi i)
    mask := targetMask tagOf b }

def Earlier (L : Layout l r k) (a : Fin l) (i : Fin k)
    (x y : Coordinate k → List Bool) : Prop :=
  treeLt (y .precedence) (x .precedence) ∧ ¬ (L.cut a x (.lo i)).Includes (y (.lo i))

def Later (L : Layout l r k) (a : Fin l) (i : Fin k)
    (x y : Coordinate k → List Bool) : Prop :=
  treeLt (x .precedence) (y .precedence) ∧ (L.cut a x (.hi i)).Includes (y (.lo i))

theorem earlier_answer_iff (L : Layout l r k) (tagOf : Fin s → Fin l)
    (b : Fin l) (t : Fin k) (storage : Query s r)
    {qs : Fin m → Query s r} {q : List Bool → Fin s} {V : List Bool → Fin r → List Bool}
    (e : Fin m) (he : qs e = earlierQuery L tagOf b t storage)
    (h : LocalRun (qs e) q V) (hb : Breaks (qs e) q) (ex : TreeExtrema.Exact (layout qs) V)
    (u : List Bool) (hprec : ∀ x, readCoordinates L V x .precedence = x) :
    (qs e).answer (q u) = true ↔
      ∃ v, tagOf (q v) = b ∧ Earlier L (tagOf (q u)) t (readCoordinates L V u) (readCoordinates L V v) := by
  rw [query_answer_iff e h hb ex u, he]
  apply exists_congr
  intro v
  have hread (x : List Bool) : V x (L.register .precedence) = x := hprec x
  simp only [earlierQuery, targetMask, beq_iff_eq, Scope.contains, Side.inside, Earlier,
    Layout.cut, readCoordinates, hread, orientedOrder, Bool.false_eq_true, ite_false]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  let x := V v (L.register (.lo t))
  let p := V u (L.register (.lo t))
  let c := L.closed (tagOf (q u)) (.lo t)
  change (if !c then treeAxisOrder.le p x else treeLt p x) ↔ ¬ (Code.mk p c).Includes x
  cases c with
  | false => simpa [AxisOrder.le, treeAxisOrder, or_comm, eq_comm] using (not_includes_iff p x false).symm
  | true => simpa using (not_includes_iff p x true).symm

theorem later_answer_iff (L : Layout l r k) (tagOf : Fin s → Fin l)
    (b : Fin l) (t : Fin k) (storage : Query s r)
    {qs : Fin m → Query s r} {q : List Bool → Fin s} {V : List Bool → Fin r → List Bool}
    (e : Fin m) (he : qs e = laterQuery L tagOf b t storage)
    (h : LocalRun (qs e) q V) (hb : Breaks (qs e) q) (ex : TreeExtrema.Exact (layout qs) V)
    (u : List Bool) (hprec : ∀ x, readCoordinates L V x .precedence = x) :
    (qs e).answer (q u) = true ↔
      ∃ v, tagOf (q v) = b ∧ Later L (tagOf (q u)) t (readCoordinates L V u) (readCoordinates L V v) := by
  rw [query_answer_iff e h hb ex u, he]
  apply exists_congr
  intro v
  have hread (x : List Bool) : V x (L.register .precedence) = x := hprec x
  simp only [laterQuery, targetMask, beq_iff_eq, Scope.contains, Side.inside, Later,
    Layout.cut, readCoordinates, hread, orientedOrder, ite_true]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  cases L.closed (tagOf (q u)) (.hi t) <;>
    simp [Code.Includes, AxisOrder.le, treeAxisOrder, eq_comm, or_comm]

/-- For a genuine protected target, one of the two tests expresses precisely
incomparability with the source. Strict precedence also ensures distinctness. -/

theorem actual_incomparable_iff {I : NormalForm.Input} {K : ColoredOrder.{u} I.colors}
    {hK : Models I K} {L : Layout l r I.colors} {E : LinearExtension K}
    {D : ProfileCodes hK} {tag : K.Domain → Fin l}
    {read : K.Domain → Coordinate I.colors → List Bool} (R : Realizes L E D tag read)
    (hreg : DenseProtectedChains I K) (a : K.Domain)
    {t : Fin I.colors} (b : (LinearExtension.protectedChain hK t).Point) :
    Incomparable K a b.val ↔
      Earlier L (tag a) t (read a) (read b.val) ∨ Later L (tag a) t (read a) (read b.val) := by
  have rankEq : read b.val (.lo t) = (D t).rank b :=
    congrArg Code.boundary ((R.lo b.val t).trans (D.lo_at_anchor hreg b))
  have lo : (L.cut (tag a) (read a) (.lo t)).Includes (read b.val (.lo t)) ↔ K.lt b.val a := by
    rw [R.lo, rankEq]
    exact (D.lo_member a b).symm
  have hi : (L.cut (tag a) (read a) (.hi t)).Includes (read b.val (.lo t)) ↔ ¬ K.lt a b.val := by
    rw [R.hi, rankEq]
    exact (D.hi_member a b).symm
  simp only [Earlier, Later, lo, hi, ← R.precedes]
  constructor
  · rintro ⟨hne, hab, hba⟩
    exact (E.total hne).elim (fun h => Or.inr ⟨h, hab⟩) (fun h => Or.inl ⟨h, hba⟩)
  · rintro (⟨hl, hn⟩ | ⟨hl, hn⟩)
    · refine ⟨fun he => E.irrefl _ (he ▸ hl), ?_, hn⟩
      exact fun h => E.irrefl _ (E.trans hl (E.extendsOrder h))
    · refine ⟨fun he => E.irrefl _ (he ▸ hl), hn, ?_⟩
      exact fun h => E.irrefl _ (E.trans hl (E.extendsOrder h))

/-- The two incomparable-target branches together decide whether the
selected protected class contains a genuine incomparable witness. -/
theorem incomparableAnswer_model_iff {I : NormalForm.Input} {K : ColoredOrder.{u} I.colors}
    {hK : Models I K} {L : Layout l r I.colors} {E : LinearExtension K}
    {D : ProfileCodes hK} {tag : K.Domain → Fin l}
    {read : K.Domain → Coordinate I.colors → List Bool}
    (R : Realizes L E D tag read) (hreg : DenseProtectedChains I K)
    {tagOf : Fin s → Fin l} {q : List Bool → Fin s} {V : List Bool → Fin r → List Bool}
    {b : Fin l} {axis : Fin I.colors} (view : TargetClass hK L tag read tagOf q V b axis)
    {qs : Fin m → Query s r} (e d : Fin m) (storeEarly storeLate : Query s r)
    (he : qs e = earlierQuery L tagOf b axis storeEarly)
    (hd : qs d = laterQuery L tagOf b axis storeLate)
    (h : ∀ i, LocalRun (qs i) q V ∧ Breaks (qs i) q) (hex : TreeExtrema.Exact (layout qs) V)
    (a : K.Domain) (u : List Bool) (htag : tagOf (q u) = tag a)
    (hread : readCoordinates L V u = read a)
    (hprec : ∀ x, readCoordinates L V x .precedence = x) :
    ((qs e).answer (q u) || (qs d).answer (q u)) = true ↔
      ∃ x : (LinearExtension.protectedChain hK axis).Point, tag x.val = b ∧ Incomparable K a x.val := by
  rw [Bool.or_eq_true,
    earlier_answer_iff L tagOf b axis storeEarly e he (h e).1 (h e).2 hex u hprec,
    later_answer_iff L tagOf b axis storeLate d hd (h d).1 (h d).2 hex u hprec,
    htag, hread, view.exists_iff (Earlier L (tag a) axis (read a)),
    view.exists_iff (Later L (tag a) axis (read a))]
  constructor
  · rintro (⟨x, hx, hearly⟩ | ⟨x, hx, hlate⟩)
    · exact ⟨x, hx, (actual_incomparable_iff R hreg a x).mpr (Or.inl hearly)⟩
    · exact ⟨x, hx, (actual_incomparable_iff R hreg a x).mpr (Or.inr hlate)⟩
  · rintro ⟨x, hx, hinc⟩
    rcases (actual_incomparable_iff R hreg a x).mp hinc with hearly | hlate
    · exact Or.inl ⟨x, hx, hearly⟩
    · exact Or.inr ⟨x, hx, hlate⟩

end FO2PO.ProtectedIncomparableQueries

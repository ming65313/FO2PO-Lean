import FO2PO.TreeQueryCompiler
import FO2PO.Reconstruction

/-! Compare a rank-coded cut with a named initial segment by asking two
filtered existence queries over the protected chain. -/

namespace FO2PO.ProtectedCutQueries

open TreeQueryCompiler TreeQueries ModelPrep OrbitPairs
open Reconstruction (Included)

/-- A cut code at a source node has a boundary register and a flag specifying
whether its boundary is included. Candidate nodes are the protected chain
selected by `chain`. A named segment is given by another unary label. -/
structure CutCode (s r : Nat) where
  rank : Fin r
  boundary : Fin r
  chain : Fin s → Bool
  named : Fin s → Bool
  closed : Fin s → Bool

def cut (C : CutCode s r) (q : Node → Fin s) (V : Node → Fin r → Node)
    (u : Node) (t : Node) : Prop :=
  C.chain (q t) = true ∧
    (treeLt (V t C.rank) (V u C.boundary) ∨
      (C.closed (q u) = true ∧ V t C.rank = V u C.boundary))

def namedCut (C : CutCode s r) (q : Node → Fin s) (t : Node) : Prop :=
  C.chain (q t) = true ∧ C.named (q t) = true

/-- Witness a protected point included in the coded cut but absent from
the named one. A closed boundary uses a weak lower comparison. -/
def excess (C : CutCode s r) (storage : Query s r) : Query s r :=
  { storage with
    scope := .whole
    lower := true
    weak := C.closed
    value := C.rank
    threshold := C.boundary
    mask := fun tag => C.chain tag && !C.named tag }

/-- Witness a named-cut point rejected by the coded cut. Equality is an
obstruction exactly at an open boundary. -/
def deficit (C : CutCode s r) (storage : Query s r) : Query s r :=
  { storage with
    scope := .whole
    lower := false
    weak := fun tag => !C.closed tag
    value := C.rank
    threshold := C.boundary
    mask := fun tag => C.chain tag && C.named tag }

theorem excess_answer_iff {qs : Fin k → Query s r} {q : Node → Fin s} {V : Node → Fin r → Node}
    (C : CutCode s r) (storage : Query s r) (i : Fin k) (hi : qs i = excess C storage)
    (h : LocalRun (qs i) q V) (hb : Breaks (qs i) q) (ex : TreeExtrema.Exact (layout qs) V) (u : Node) :
    (qs i).answer (q u) = true ↔ ∃ t, cut C q V u t ∧ ¬ namedCut C q t := by
  have hQuery := query_answer_iff i h hb ex u
  rw [hQuery, hi]
  simp only [excess, Scope.contains, true_and, Bool.and_eq_true,
    cut, namedCut, orientedOrder, ite_true, AxisOrder.le, treeAxisOrder]
  apply exists_congr
  intro t
  cases C.chain (q t) <;> cases C.named (q t) <;> cases C.closed (q u) <;> simp
  exact ⟨(fun p => p.elim (fun he => Or.inr he.symm) Or.inl),
    (fun p => p.elim Or.inr (fun he => Or.inl he.symm))⟩

theorem deficit_answer_iff {qs : Fin k → Query s r} {q : Node → Fin s} {V : Node → Fin r → Node}
    (C : CutCode s r) (storage : Query s r) (i : Fin k) (hi : qs i = deficit C storage)
    (h : LocalRun (qs i) q V) (hb : Breaks (qs i) q) (ex : TreeExtrema.Exact (layout qs) V) (u : Node) :
    (qs i).answer (q u) = true ↔ ∃ t, namedCut C q t ∧ ¬ cut C q V u t := by
  have hQuery := query_answer_iff i h hb ex u
  rw [hQuery, hi]
  simp only [deficit, Scope.contains, true_and, Bool.and_eq_true,
    cut, namedCut, orientedOrder, Bool.false_eq_true, ite_false, AxisOrder.le, treeAxisOrder]
  apply exists_congr
  intro t
  let x := V t C.rank
  let y := V u C.boundary
  change (C.chain (q t) = true ∧ C.named (q t) = true) ∧
      (if (! C.closed (q u)) = true then y = x ∨ treeLt y x else treeLt y x) ↔
    (C.chain (q t) = true ∧ C.named (q t) = true) ∧
      ¬ (C.chain (q t) = true ∧ (treeLt x y ∨ (C.closed (q u) = true ∧ x = y)))
  apply and_congr_right
  rintro ⟨hc, _⟩
  rw [show C.chain (q t) = true from hc]
  cases C.closed (q u) <;> simp only [Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true,
    ite_false, false_and, true_and, or_false, not_or]
  · constructor
    · rintro (he | hlt)
      · intro hlt
        rw [he] at hlt
        exact treeLt_irrefl _ hlt
      · exact fun ha => treeLt_irrefl _ (treeLt_trans ha hlt)
    · intro hn
      rcases treeLt_total x y with hr | hl | hg
      · exact Or.inl hr.symm
      · exact (hn hl).elim
      · exact Or.inr hg
  · constructor
    · intro hlt
      refine ⟨fun ha => treeLt_irrefl _ (treeLt_trans ha hlt), ?_⟩
      intro he
      exact treeLt_irrefl _ (he ▸ hlt)
    · rintro ⟨hn, hne⟩
      rcases treeLt_total x y with hr | hl | hg
      · exact (hne hr).elim
      · exact (hn hl).elim
      · exact hg

private theorem false_iff_no_witness {b : Bool} {P : Node → Prop}
    (h : b = true ↔ ∃ t, P t) :
    b = false ↔ ∀ t, ¬ P t := by
  constructor
  · intro hb t ht
    have ht' := h.mpr ⟨t, ht⟩
    rw [hb] at ht'
    contradiction
  · intro hn
    cases hb : b
    · rfl
    · obtain ⟨t, ht⟩ := h.mp hb
      exact (hn t ht).elim

/-- The two answer bits determine the exact inclusions between the coded
cut at a node and its named initial segment. -/
theorem inclusion_answers {qs : Fin k → Query s r} {q : Node → Fin s} {V : Node → Fin r → Node}
    (C : CutCode s r) (outside inside : Query s r) {e d : Fin k}
    (he : qs e = excess C outside) (hd : qs d = deficit C inside)
    (h : ∀ i, LocalRun (qs i) q V ∧ Breaks (qs i) q)
    (ex : TreeExtrema.Exact (layout qs) V) (u : Node) :
    ((qs e).answer (q u) = false ↔ Included (cut C q V u) (namedCut C q)) ∧
    ((qs d).answer (q u) = false ↔ Included (namedCut C q) (cut C q V u)) := by
  classical
  refine ⟨?_, ?_⟩
  · refine (false_iff_no_witness (excess_answer_iff C outside e he (h e).1 (h e).2 ex u)).trans ?_
    simp only [Included, not_and, Classical.not_not]
  · refine (false_iff_no_witness (deficit_answer_iff C inside d hd (h d).1 (h d).2 ex u)).trans ?_
    simp only [Included, not_and, Classical.not_not]


/-- Check equality of the cut read from a register and the named segment. -/
def sameCut (outside inside : Query s r) (p : Fin s) : Bool :=
  !outside.answer p && !inside.answer p

theorem sameCut_iff {qs : Fin k → Query s r} {q : Node → Fin s} {V : Node → Fin r → Node}
    (C : CutCode s r) (outTag inTag : Query s r) {e d : Fin k}
    (he : qs e = excess C outTag) (hd : qs d = deficit C inTag)
    (h : ∀ i, LocalRun (qs i) q V ∧ Breaks (qs i) q)
    (ex : TreeExtrema.Exact (layout qs) V) (u : Node) :
    sameCut (qs e) (qs d) (q u) = true ↔ cut C q V u = namedCut C q := by
  obtain ⟨hl, hr⟩ := inclusion_answers C outTag inTag he hd h ex u
  have neg (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  simp only [sameCut, Bool.and_eq_true, neg, hl, hr]
  constructor
  · rintro ⟨ha, hb⟩
    exact funext fun t => propext ⟨fun h => ha h, fun h => hb h⟩
  · rintro heq
    rw [heq]
    exact ⟨fun {_} h => h, fun {_} h => h⟩

/-- A strict increase along the marked chain fails exactly when some earlier
marked node has a rank at least the current rank. -/
def rankViolation (rank : Fin r) (marked : Fin s → Bool) (storage : Query s r) : Query s r :=
  { storage with
    scope := .side .before
    lower := false
    weak := fun _ => true
    value := rank
    threshold := rank
    mask := marked }

theorem rankViolation_false_iff {qs : Fin k → Query s r} {q : Node → Fin s} {V : Node → Fin r → Node}
    (rank : Fin r) (marked : Fin s → Bool) (storage : Query s r) (i : Fin k)
    (hi : qs i = rankViolation rank marked storage)
    (h : LocalRun (qs i) q V) (hb : Breaks (qs i) q) (ex : TreeExtrema.Exact (layout qs) V) (u : Node) :
    (qs i).answer (q u) = false ↔ ∀ t, marked (q t) = true → treeLt t u → treeLt (V t rank) (V u rank) := by
  have hq := query_answer_iff i h hb ex u
  rw [hi] at hq
  have hh := false_iff_no_witness hq
  rw [hi]
  refine hh.trans ?_
  simp only [rankViolation, Scope.contains, Side.inside, orientedOrder, Bool.false_eq_true,
    ite_false, ite_true, AxisOrder.le, treeAxisOrder]
  constructor
  · intro hf t hm hlt
    rcases treeLt_total (V t rank) (V u rank) with he | ha | ha
    · exact (hf t ⟨hm, hlt, Or.inl he.symm⟩).elim
    · exact ha
    · exact (hf t ⟨hm, hlt, Or.inr ha⟩).elim
  · rintro hm t ⟨hs, hp, he | hl⟩
    · have hh := hm t hs hp
      rw [he] at hh
      exact treeLt_irrefl _ hh
    · exact treeLt_irrefl _ (treeLt_trans (hm t hs hp) hl)


/-- The minimum of the strict marked suffix. Its attainment flag detects an
immediate successor in the marked chain. -/
def suffixMinimum (rank : Fin r) (marked : Fin s → Bool) (storage : Query s r) : Query s r :=
  { storage with
    scope := .side .after
    lower := true
    value := rank
    threshold := rank
    mask := marked }

theorem suffixMinimum_attained_iff {qs : Fin k → Query s r} {q : Node → Fin s}
    {V : Node → Fin r → Node} (rank : Fin r) (marked : Fin s → Bool) (storage : Query s r)
    (i : Fin k) (hi : qs i = suffixMinimum rank marked storage)
    (h : LocalRun (qs i) q V) (hb : Breaks (qs i) q)
    (ex : TreeExtrema.Exact (layout qs) V) (u : Node) :
    (qs i).resultHit (q u) = true ↔
      ∃ v, marked (q v) = true ∧ treeLt u v ∧
        ∀ w, marked (q w) = true → treeLt u w → treeAxisOrder.le (V v rank) (V w rank) := by
  let O := orientedOrder true treeAxisOrder
  have rev (a b : Node) : O.le a b ↔ treeAxisOrder.le b a := by
    change a = b ∨ treeLt b a ↔ b = a ∨ treeLt b a
    exact or_congr eq_comm Iff.rfl
  have hs : Summarizes O (V [] storage.sentinel) (fun t => V t rank)
      (fun t => marked (q t) = true ∧ treeLt u t) ⟨V u storage.result, storage.resultHit (q u)⟩ := by
    have hh := result_summary i h hb ex u
    simpa only [hi, suffixMinimum, Scope.contains, Side.inside] using hh
  have hbot (v : Node) : O.le (V [] storage.sentinel) (V v rank) := by
    have hh := sentinel_le_value h v
    simpa only [hi, suffixMinimum] using hh
  rw [hi]
  change storage.resultHit (q u) = true ↔ _
  constructor
  · intro ht
    obtain ⟨v, ⟨hv, hu⟩, hvBound⟩ := hs.hit.mp ht
    refine ⟨v, hv, hu, fun w hw huw => ?_⟩
    have hle := (rev ..).mp (hs.sup.2.1 w ⟨hw, huw⟩)
    simpa only [hvBound] using hle
  · rintro ⟨v, hv, hu, hmin⟩
    have hUpper := hs.sup.2.1 v ⟨hv, hu⟩
    have hLeast := hs.sup.2.2 (V v rank) (hbot v) (fun w hw => (rev ..).mpr (hmin w hw.1 hw.2))
    exact hs.hit.mpr ⟨v, ⟨hv, hu⟩, O.le_antisymm hUpper hLeast⟩

/-- Flag tests for density of the marked nodes. The rank only needs to
increase on the marked chain. -/
theorem dense_iff_suffixMinimum_unattained {qs : Fin k → Query s r} {q : Node → Fin s}
    {V : Node → Fin r → Node} (rank : Fin r) (marked : Fin s → Bool) (storage : Query s r)
    (i : Fin k) (hi : qs i = suffixMinimum rank marked storage)
    (h : LocalRun (qs i) q V) (hb : Breaks (qs i) q)
    (ex : TreeExtrema.Exact (layout qs) V)
    (strict : ∀ a b, marked (q a) = true → marked (q b) = true → treeLt a b →
      treeLt (V a rank) (V b rank)) :
    (∀ u v, marked (q u) = true → marked (q v) = true → treeLt u v →
        ∃ w, marked (q w) = true ∧ treeLt u w ∧ treeLt w v) ↔
      ∀ u, marked (q u) = true → (qs i).resultHit (q u) = false := by
  have noMin u := false_iff_no_witness (suffixMinimum_attained_iff rank marked storage i hi h hb ex u)
  constructor
  · intro hd u hu
    apply (noMin u).mpr
    rintro v ⟨hv, huv, hl⟩
    obtain ⟨w, hw, huw, hwv⟩ := hd u v hu hv huv
    have hy := strict w v hw hv hwv
    exact treeLt_irrefl _ (treeAxisOrder.lt_of_lt_le hy (hl w hw huw))
  · intro hn u v hu hv huv
    have hn' := (noMin u).mp (hn u hu) v
    have hex : ∃ w, marked (q w) = true ∧ treeLt u w ∧ ¬ treeAxisOrder.le (V v rank) (V w rank) := by
      apply Classical.byContradiction
      intro hnone
      apply hn'
      refine ⟨hv, huv, fun w hw huw => ?_⟩
      exact Classical.byContradiction (fun h => hnone ⟨w, hw, huw, h⟩)
    obtain ⟨w, hw, huw, hbad⟩ := hex
    refine ⟨w, hw, huw, ?_⟩
    rcases treeLt_total w v with he | hl | hg
    · exact (hbad (Or.inl (congrArg (fun t => V t rank) he.symm))).elim
    · exact hl
    · exact (hbad (Or.inr (strict v w hv hw hg))).elim


/-- Singleton-or-empty chains are exactly those in which no marked node
has another marked node in its strict prefix. -/
theorem atMostOne_iff_no_marked_prefix {qs : Fin k → Query s r} {q : Node → Fin s}
    {V : Node → Fin r → Node}
    (marked : Fin s → Bool) (storage : Query s r) (i : Fin k)
    (hi : qs i = existence (.side .before) marked storage)
    (h : LocalRun (qs i) q V) (hb : Breaks (qs i) q)
    (ex : TreeExtrema.Exact (layout qs) V) :
    (∀ a b, marked (q a) = true → marked (q b) = true → a = b) ↔
      ∀ b, marked (q b) = true → (qs i).answer (q b) = false := by
  have hb' (u : Node) : (qs i).answer (q u) = false ↔ ∀ t, ¬ (marked (q t) = true ∧ treeLt t u) :=
    false_iff_no_witness (existence_answer_iff _ marked storage i hi h hb ex u)
  constructor
  · intro hOne b hb
    refine (hb' b).mpr (fun a ⟨ha, hab⟩ => ?_)
    rw [hOne a b ha hb] at hab
    exact treeLt_irrefl _ hab
  · intro hNo a b ha hb
    rcases treeLt_total a b with he | hab | hba
    · exact he
    · exact ((hb' b).mp (hNo b hb) a ⟨ha, hab⟩).elim
    · exact ((hb' a).mp (hNo a ha) b ⟨hb, hba⟩).elim

/-- Check both missing-endpoint conditions by filtered existence queries
over the strict prefix and the strict suffix. -/
theorem noEndpoints_iff_prefix_suffix {qs : Fin k → Query s r} {q : Node → Fin s}
    {V : Node → Fin r → Node}
    (marked : Fin s → Bool) (left right : Query s r) (i j : Fin k)
    (hi : qs i = existence (.side .before) marked left)
    (hj : qs j = existence (.side .after) marked right)
    (hs : ∀ i, LocalRun (qs i) q V ∧ Breaks (qs i) q)
    (ex : TreeExtrema.Exact (layout qs) V) :
    (∀ u, marked (q u) = true →
      (∃ t, marked (q t) = true ∧ treeLt t u) ∧ (∃ t, marked (q t) = true ∧ treeLt u t)) ↔
      ∀ u, marked (q u) = true → (qs i).answer (q u) = true ∧ (qs j).answer (q u) = true := by
  constructor
  · intro h u hu
    exact ⟨(existence_answer_iff _ marked left i hi (hs i).1 (hs i).2 ex u).mpr (h u hu).1,
      (existence_answer_iff _ marked right j hj (hs j).1 (hs j).2 ex u).mpr (h u hu).2⟩
  · intro h u hu
    exact ⟨(existence_answer_iff _ marked left i hi (hs i).1 (hs i).2 ex u).mp (h u hu).1,
      (existence_answer_iff _ marked right j hj (hs j).1 (hs j).2 ex u).mp (h u hu).2⟩

end FO2PO.ProtectedCutQueries

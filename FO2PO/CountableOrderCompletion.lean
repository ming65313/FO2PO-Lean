import FO2PO.CutOrbits
import FO2PO.TreeEmbedding
import FO2PO.TreeExtrema

/-! A conditionally complete data order and a countable restriction that
preserves the specified least upper bounds and greatest lower bounds. -/
namespace FO2PO.CountableOrderCompletion

open CutOrbits ModelPrep NormalForm OrbitPairs Reconstruction TreeRegisters

private abbrev Node := List Bool

/-- Nonempty proper initial segments without a greatest element. -/
def DataValue := {C : TreeCut //
  (∃ x, C.val x) ∧ (∃ x, ¬ C.val x) ∧ ∀ x, C.val x → ∃ y, C.val y ∧ treeLt x y}

def order : AxisOrder DataValue where
  lt a b := treeCutOrder.lt a.val b.val
  irrefl a := treeCutOrder.irrefl a.val
  trans := treeCutOrder.trans
  total a b := (treeCutOrder.total a.val b.val).imp Subtype.ext id

theorem le_iff {a b : DataValue} : order.le a b ↔ Included a.val.val b.val.val := by
  exact Iff.trans (or_congr ⟨congrArg Subtype.val, Subtype.ext⟩ Iff.rfl) treeCutOrder_le_iff

def principal (p : Node) : DataValue :=
  ⟨TreeCut.before p, treeLt_no_min p, ⟨p, treeLt_irrefl p⟩,
    fun _ hx => let ⟨y, hl, hr⟩ := treeLt_dense hx; ⟨y, hr, hl⟩⟩

theorem principal_lt_iff {p q : Node} : order.lt (principal p) (principal q) ↔ treeLt p q :=
  treeCut_before_lt_before_iff

theorem exists_principal_between {a b : DataValue} (h : order.lt a b) :
    ∃ p, order.lt a (principal p) ∧ order.lt (principal p) b := by
  obtain ⟨_, x, hxb, hxa⟩ := h
  obtain ⟨p, hp, hxp⟩ := b.property.2.2 x hxb
  refine ⟨p, ⟨?_, x, hxp, hxa⟩, ⟨fun {_} hy => b.val.property hy hp, p, hp, treeLt_irrefl p⟩⟩
  intro y hy
  rcases treeLt_total y x with eq | lt | gt
  · exact (hxa (eq ▸ hy)).elim
  · exact treeLt_trans lt hxp
  · exact (hxa (a.val.property gt hy)).elim

theorem exists_principal_below (a : DataValue) : ∃ p, order.lt (principal p) a := by
  obtain ⟨p, hp⟩ := a.property.1
  exact ⟨p, ⟨fun {_} hy => a.val.property hy hp, p, hp, treeLt_irrefl p⟩⟩

theorem exists_principal_above (a : DataValue) : ∃ p, order.lt a (principal p) := by
  obtain ⟨x, hx⟩ := a.property.2.1
  obtain ⟨p, hp⟩ := treeLt_no_max x
  refine ⟨p, ⟨?_, x, hp, hx⟩⟩
  intro y hy
  rcases treeLt_total y x with eq | lt | gt
  · exact (hx (eq ▸ hy)).elim
  · exact treeLt_trans lt hp
  · exact (hx (a.val.property gt hy)).elim

/-- Least upper bound of a nonempty bounded family, given by its union. -/
theorem exists_sup {P : DataValue → Prop} (present : ∃ a, P a)
    (bounded : ∃ u, ∀ a, P a → order.le a u) :
    ∃ z, (∀ a, P a → order.le a z) ∧
      ∀ u, (∀ a, P a → order.le a u) → order.le z u := by
  obtain ⟨a, ha⟩ := present
  obtain ⟨u, hu⟩ := bounded
  let S : TreeCut := ⟨fun x => ∃ a, P a ∧ a.val.val x, fun {_ _} lt ⟨a, ha, h⟩ =>
    ⟨a, ha, a.val.property lt h⟩⟩
  have inhabited : ∃ x, S.val x := by
    obtain ⟨x, hx⟩ := a.property.1
    exact ⟨x, a, ha, hx⟩
  have proper : ∃ x, ¬ S.val x := by
    obtain ⟨x, hx⟩ := u.property.2.1
    exact ⟨x, fun ⟨b, hb, hbx⟩ => hx (le_iff.mp (hu b hb) hbx)⟩
  let z : DataValue := ⟨S, inhabited, proper, fun _ ⟨b, hb, hx⟩ =>
    let ⟨y, hy, lt⟩ := b.property.2.2 _ hx
    ⟨y, ⟨b, hb, hy⟩, lt⟩⟩
  exact ⟨z, fun b hb => le_iff.mpr (fun {_} hx => ⟨b, hb, hx⟩),
    fun _ h => le_iff.mpr (fun {_} ⟨b, hb, hx⟩ => le_iff.mp (h b hb) hx)⟩

/-- Greatest lower bound, using the open part of the intersection.
This keeps the principal cut at an infimum whose intersection has a maximum. -/
theorem exists_inf {P : DataValue → Prop} (present : ∃ a, P a)
    (bounded : ∃ l, ∀ a, P a → order.le l a) :
    ∃ z, (∀ a, P a → order.le z a) ∧
      ∀ l, (∀ a, P a → order.le l a) → order.le l z := by
  obtain ⟨a, ha⟩ := present
  obtain ⟨l, hl⟩ := bounded
  let S : TreeCut := ⟨fun x => ∃ y, treeLt x y ∧ ∀ a, P a → a.val.val y,
    fun {_ _} lt ⟨y, h, hy⟩ => ⟨y, treeLt_trans lt h, hy⟩⟩
  have includes (b : DataValue) (hb : ∀ a, P a → order.le b a) : Included b.val.val S.val := by
    intro x hx
    obtain ⟨y, hy, lt⟩ := b.property.2.2 x hx
    exact ⟨y, lt, fun c hc => le_iff.mp (hb c hc) hy⟩
  have included (b : DataValue) (hb : P b) : Included S.val b.val.val :=
    fun {_} ⟨_, lt, h⟩ => b.val.property lt (h b hb)
  have inhabited : ∃ x, S.val x := by
    obtain ⟨x, hx⟩ := l.property.1
    exact ⟨x, includes l hl hx⟩
  have proper : ∃ x, ¬ S.val x := by
    obtain ⟨x, hx⟩ := a.property.2.1
    exact ⟨x, fun h => hx (included a ha h)⟩
  let z : DataValue := ⟨S, inhabited, proper, fun _ ⟨y, lt, h⟩ =>
    let ⟨p, hp, hq⟩ := treeLt_dense lt
    ⟨p, ⟨y, hq, h⟩, hp⟩⟩
  exact ⟨z, fun b hb => le_iff.mpr (included b hb), fun b hb => le_iff.mpr (includes b hb)⟩

/-- Keep all supplied values and the countable dense set of principal cuts. -/
def Selected (v : Nat → DataValue) (a : DataValue) : Prop :=
  (∃ i, v i = a) ∨ ∃ p, principal p = a

private def selectedEnumeration (v : Nat → DataValue) : Enumeration {a // Selected v a} where
  get n :=
    if n % 2 = 0 then ⟨v (n / 2), Or.inl ⟨_, rfl⟩⟩
    else ⟨principal (treeDecode (n / 2)), Or.inr ⟨_, rfl⟩⟩
  covers a := by
    rcases a.property with ⟨i, hi⟩ | ⟨p, hp⟩
    · refine ⟨2 * i, Subtype.ext ?_⟩
      have m : 2 * i % 2 = 0 := by omega
      have d : 2 * i / 2 = i := by omega
      simpa only [m, d, ite_true] using hi
    · refine ⟨2 * treeCode p + 1, Subtype.ext ?_⟩
      have m : (2 * treeCode p + 1) % 2 ≠ 0 := by omega
      have d : (2 * treeCode p + 1) / 2 = treeCode p := by omega
      simpa only [m, d, treeDecode_treeCode, ite_false] using hp

/-- The countable restriction is order-isomorphic to the entire register
order. Surjectivity precludes extra bounds at unrepresented register values. -/
theorem selected_treeIso (v : Nat → DataValue) :
    ∃ (encode : {a // Selected v a} → Node) (decode : Node → {a // Selected v a}),
      (∀ a, decode (encode a) = a) ∧ (∀ p, encode (decode p) = p) ∧
      ∀ a b, treeLt (encode a) (encode b) ↔ order.lt a.val b.val := by
  classical
  let S := {a // Selected v a}
  obtain ⟨embed, injective, cmp⟩ :=
    exists_treeEmbedding (selectedEnumeration v) (fun a b : S => order.lt a.val b.val)
      (fun a => order.irrefl a.val) (fun {_ _ _} => order.trans)
      (fun {a b} h => (order.total a.val b.val).elim
        (fun eq => (h (Subtype.ext eq)).elim) id)
  let Range (p : Node) := ∃ a, embed a = p
  have dense : DenseMarked Range := by
    refine ⟨⟨embed ⟨principal [], Or.inr ⟨[], rfl⟩⟩, _, rfl⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      obtain ⟨p, hp⟩ := exists_principal_below a.val
      let b : S := ⟨principal p, Or.inr ⟨p, rfl⟩⟩
      exact ⟨embed b, ⟨b, rfl⟩, (cmp b a).mp hp⟩
    · rintro _ ⟨a, rfl⟩
      obtain ⟨p, hp⟩ := exists_principal_above a.val
      let b : S := ⟨principal p, Or.inr ⟨p, rfl⟩⟩
      exact ⟨embed b, ⟨b, rfl⟩, (cmp a b).mp hp⟩
    · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ hab
      obtain ⟨p, hl, hr⟩ := exists_principal_between ((cmp a b).mpr hab)
      let c : S := ⟨principal p, Or.inr ⟨p, rfl⟩⟩
      exact ⟨embed c, ⟨c, rfl⟩, (cmp a c).mp hl, (cmp c b).mp hr⟩
  obtain ⟨iso, range, onto, orderIff⟩ := exists_markedDenseIso dense
  let fromTree (p : Node) : S := Classical.choose (range p)
  have image (p : Node) : embed (fromTree p) = iso p := Classical.choose_spec (range p)
  have left (p q : Node) : order.lt (fromTree p).val (fromTree q).val ↔ treeLt p q := by
    rw [cmp, image, image, orderIff]
  have inj {p q : Node} (h : fromTree p = fromTree q) : p = q := by
    rcases treeLt_total p q with he | hl | hr
    · exact he
    · exact (order.irrefl _ (h ▸ (left p q).mpr hl)).elim
    · exact (order.irrefl _ (h ▸ (left q p).mpr hr)).elim
  have surj (a : S) : ∃ p, fromTree p = a := by
    obtain ⟨p, hp⟩ := onto (embed a) ⟨a, rfl⟩
    exact ⟨p, injective ((image p).trans hp)⟩
  let toTree (a : S) := Classical.choose (surj a)
  have preimage (a : S) : fromTree (toTree a) = a := Classical.choose_spec (surj a)
  refine ⟨toTree, fromTree, preimage, fun p => inj (preimage (fromTree p)), ?_⟩
  intro a b
  change treeLt (toTree a) (toTree b) ↔ order.lt a.val b.val
  simpa only [preimage] using (left (toTree a) (toTree b)).symm

/-- The registered lower and upper bounds are exact in the ambient data order. -/
def Exact {k r : Nat} (L : TreeExtrema.Layout k r) (V : Node → Fin r → DataValue) : Prop :=
  ∀ i u,
    IsSubtreeSup order (fun t => V t (L.value i)) u (V u (L.upper i)) ∧
    (∀ t, InSubtree t u → order.le (V u (L.lower i)) (V t (L.value i))) ∧
    (∀ x, (∀ t, InSubtree t u → order.le x (V t (L.value i))) → order.le x (V u (L.lower i)))

/-- Recode all registers together. The new values preserve cross-node order
tests, and each declared subtree bound remains exact in full tree inorder. -/
theorem recode_registers {r : Nat} (V : Node → Fin r → DataValue) :
    ∃ W : Node → Fin r → Node,
      (∀ u i v j, V u i = V v j ↔ W u i = W v j) ∧
      (∀ u i v j, order.lt (V u i) (V v j) ↔ treeLt (W u i) (W v j)) ∧
      (∀ {k} (L : TreeExtrema.Layout k r), Exact L V → TreeExtrema.Exact L W) ∧
      ∃ atValue : Node → DataValue,
        (∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y)) ∧
        ∀ u i, atValue (W u i) = V u i := by
  let samples (n : Nat) := if hr : 0 < r then
    V (treeDecode (n / r)) ⟨n % r, Nat.mod_lt _ hr⟩ else principal []
  have sample (u : Node) (i : Fin r) : Selected samples (V u i) := by
    left
    refine ⟨treeCode u * r + i.val, ?_⟩
    have hr : 0 < r := Nat.zero_lt_of_lt i.isLt
    simp [samples, hr, Nat.mul_comm (treeCode u) r, Nat.mul_add_div,
      Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt, treeDecode_treeCode]
  obtain ⟨encode, decode, left, right, link⟩ := selected_treeIso samples
  let val (u : Node) (i : Fin r) : {a // Selected samples a} := ⟨V u i, sample u i⟩
  let W (u : Node) (i : Fin r) := encode (val u i)
  have injective {a b : {a // Selected samples a}} (h : encode a = encode b) : a = b := by
    have h' := congrArg decode h
    rwa [left, left] at h'
  have eq (a b : {a // Selected samples a}) : a.val = b.val ↔ encode a = encode b :=
    ⟨fun h => congrArg encode (Subtype.ext h), fun h => congrArg Subtype.val (injective h)⟩
  have le (a b : {a // Selected samples a}) :
      order.le a.val b.val ↔ treeAxisOrder.le (encode a) (encode b) :=
    or_congr (eq a b) (link a b).symm
  refine ⟨W, fun u i v j => eq (val u i) (val v j),
    fun u i v j => (link (val u i) (val v j)).symm, ?_, ?_⟩
  · intro k L exactV i u
    obtain ⟨upper, lowerBound, lowerGreatest⟩ := exactV i u
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro t ht
      exact (le (val t (L.value i)) (val u (L.upper i))).mp (upper.1 t ht)
    · intro x hx
      have bounds (t : Node) (ht : InSubtree t u) :
          order.le (V t (L.value i)) (decode x).val := by
        apply (le (val t (L.value i)) (decode x)).mpr
        simpa only [right] using hx t ht
      have result := (le (val u (L.upper i)) (decode x)).mp (upper.2 _ bounds)
      simpa only [right] using result
    · intro t ht
      rcases (le (val u (L.lower i)) (val t (L.value i))).mp (lowerBound t ht) with e | lt
      · exact Or.inl e.symm
      · exact Or.inr lt
    · intro x hx
      have bounds (t : Node) (ht : InSubtree t u) :
          order.le (decode x).val (V t (L.value i)) := by
        apply (le (decode x) (val t (L.value i))).mpr
        rw [right]
        rcases hx t ht with e | lt
        · exact Or.inl e.symm
        · exact Or.inr lt
      have result := (le (decode x) (val u (L.lower i))).mp (lowerGreatest _ bounds)
      rw [right] at result
      exact result.elim (fun e => Or.inl e.symm) Or.inr
  · refine ⟨fun x => (decode x).val, ?_, fun u i => congrArg Subtype.val (left (val u i))⟩
    intro x y
    simpa only [right] using link (decode x) (decode y)

end FO2PO.CountableOrderCompletion

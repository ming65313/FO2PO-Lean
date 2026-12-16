import FO2PO.ProtectedChainPlan
import FO2PO.ModelPrep

/-!
An inorder presentation of a model's linear
extension by marked nodes in full binary tree inorder. It uses the
enumeration and densification lemmas in the Windows project.


-/

namespace FO2PO.ModelPrep

open NormalForm

universe u

private abbrev Node := List Bool

private theorem treeLt_asymmetric {a b : Node} (h : treeLt a b) : ¬ treeLt b a :=
  fun h' => treeLt_irrefl _ (treeLt_trans h h')

private theorem finiteExtreme {R : Node → Node → Prop}
    (total : ∀ a b, a = b ∨ R a b ∨ R b a)
    (trans : ∀ {a b c}, R a b → R b c → R a c) (xs : List Node) :
    xs = [] ∨ ∃ e ∈ xs, ∀ y ∈ xs, y = e ∨ R y e := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons a xs ih =>
    right
    rcases ih with rfl | ⟨e, he, h⟩
    · exact ⟨a, List.mem_cons_self .., by simp⟩
    · rcases total a e with hae | hae | hea
      · exact ⟨e, List.mem_cons_of_mem _ he, fun y hy =>
          (List.mem_cons.mp hy).elim (fun hy => Or.inl (hy.trans hae)) (h y)⟩
      · refine ⟨e, List.mem_cons_of_mem _ he, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inr hae
        · exact h y hy
      · refine ⟨a, List.mem_cons_self .., ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inl rfl
        · rcases h y hy with rfl | hye
          · exact Or.inr hea
          · exact Or.inr (trans hye hea)


/-- A nonempty dense suborder of tree inorder with neither endpoint. -/
structure DenseMarked (marked : Node → Prop) : Prop where
  inhabited : ∃ x, marked x
  below : ∀ x, marked x → ∃ y, marked y ∧ treeLt y x
  above : ∀ x, marked x → ∃ y, marked y ∧ treeLt x y
  between : ∀ x y, marked x → marked y → treeLt x y →
    ∃ z, marked z ∧ treeLt x z ∧ treeLt z y

private theorem denseAll : DenseMarked (fun _ => True) where
  inhabited := ⟨[], trivial⟩
  below x _ := let ⟨y, hy⟩ := treeLt_no_min x; ⟨y, trivial, hy⟩
  above x _ := let ⟨y, hy⟩ := treeLt_no_max x; ⟨y, trivial, hy⟩
  between _ _ _ _ h := let ⟨z, hl, hr⟩ := treeLt_dense h; ⟨z, trivial, hl, hr⟩

private theorem betweenFiniteBounds {S : Node → Prop} (H : DenseMarked S) (ls rs : List Node)
    (markedL : ∀ x ∈ ls, S x) (markedR : ∀ x ∈ rs, S x)
    (h : ∀ l ∈ ls, ∀ r ∈ rs, treeLt l r) :
    ∃ b, S b ∧ (∀ l ∈ ls, treeLt l b) ∧ (∀ r ∈ rs, treeLt b r) := by
  have hLower := finiteExtreme treeLt_total (fun {_ _ _} => treeLt_trans) ls
  have hUpper := finiteExtreme (R := fun x y => treeLt y x)
    (fun x y => (treeLt_total x y).imp id Or.symm)
    (fun h₁ h₂ => treeLt_trans h₂ h₁) rs
  rcases hLower with rfl | ⟨l, hl, hmax⟩ <;> rcases hUpper with rfl | ⟨r, hr, hmin⟩
  · obtain ⟨x, hx⟩ := H.inhabited
    exact ⟨x, hx, by simp, by simp⟩
  · obtain ⟨b, hSb, hb⟩ := H.below r (markedR r hr)
    refine ⟨b, hSb, by simp, ?_⟩
    intro y hy
    rcases hmin y hy with rfl | h'
    · exact hb
    · exact treeLt_trans hb h'
  · obtain ⟨b, hSb, hb⟩ := H.above l (markedL l hl)
    refine ⟨b, hSb, ?_, by simp⟩
    intro y hy
    rcases hmax y hy with rfl | h'
    · exact hb
    · exact treeLt_trans h' hb
  · obtain ⟨b, hSb, hLb, hRb⟩ := H.between l r (markedL l hl) (markedR r hr) (h l hl r hr)
    refine ⟨b, hSb, ?_, ?_⟩
    · intro y hy
      rcases hmax y hy with rfl | h'
      · exact hLb
      · exact treeLt_trans h' hLb
    · intro y hy
      rcases hmin y hy with rfl | h'
      · exact hRb
      · exact treeLt_trans hRb h'

private def PartialInorder {X : Type u} (R : X → X → Prop)
    (ps : List (X × Node)) : Prop :=
  ∀ p ∈ ps, ∀ q ∈ ps, R p.1 q.1 ↔ treeLt p.2 q.2

private theorem extendMarked {X : Type u} {R : X → X → Prop} {S : Node → Prop}
    (H : DenseMarked S)
    (irrefl : ∀ a, ¬ R a a)
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    (total : ∀ {a b}, a ≠ b → R a b ∨ R b a)
    {ps : List (X × Node)} (hp : PartialInorder R ps) (range : ∀ p ∈ ps, S p.2) (a : X) :
    ∃ b, S b ∧ PartialInorder R ((a, b) :: ps) := by
  classical
  by_cases hmem : ∃ p ∈ ps, p.1 = a
  · obtain ⟨⟨p, b⟩, hm, hpa⟩ := hmem
    change p = a at hpa
    subst a
    have old {x : X × Node} (hx : x ∈ (p, b) :: ps) : x ∈ ps := by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hm
      · exact hx
    exact ⟨b, range (p, b) hm, fun x hx y hy => hp x (old hx) y (old hy)⟩
  · let ls := (ps.filter fun p => decide (R p.1 a)).map Prod.snd
    let rs := (ps.filter fun p => decide (R a p.1)).map Prod.snd
    have lower {l : Node} : l ∈ ls ↔ ∃ p ∈ ps, R p.1 a ∧ p.2 = l := by
      simp only [ls, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨p, ⟨h, hlt⟩, rfl⟩
        exact ⟨p, h, hlt, rfl⟩
      · rintro ⟨p, h, hlt, rfl⟩
        exact ⟨p, ⟨h, hlt⟩, rfl⟩
    have upper {r : Node} : r ∈ rs ↔ ∃ p ∈ ps, R a p.1 ∧ p.2 = r := by
      simp only [rs, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨p, ⟨h, hlt⟩, rfl⟩
        exact ⟨p, h, hlt, rfl⟩
      · rintro ⟨p, h, hlt, rfl⟩
        exact ⟨p, ⟨h, hlt⟩, rfl⟩
    have markedL (l : Node) (h : l ∈ ls) : S l := by
      obtain ⟨p, hp, _, rfl⟩ := lower.mp h
      exact range p hp
    have markedR (r : Node) (h : r ∈ rs) : S r := by
      obtain ⟨p, hp, _, rfl⟩ := upper.mp h
      exact range p hp
    obtain ⟨b, hSb, lb, ub⟩ := betweenFiniteBounds H ls rs markedL markedR (by
      intro l hl r hr
      obtain ⟨p, hp', hpa, rfl⟩ := lower.mp hl
      obtain ⟨q, hq', haq, rfl⟩ := upper.mp hr
      exact (hp p hp' q hq').mp (trans hpa haq))
    have pair (p : X × Node) (hm : p ∈ ps) :
        (R p.1 a ↔ treeLt p.2 b) ∧ (R a p.1 ↔ treeLt b p.2) := by
      have hl (h : R p.1 a) := lb _ (lower.mpr ⟨p, hm, h, rfl⟩)
      have hu (h : R a p.1) := ub _ (upper.mpr ⟨p, hm, h, rfl⟩)
      have hne : p.1 ≠ a := fun h => hmem ⟨p, hm, h⟩
      rcases total hne with h | h
      · exact ⟨⟨hl, fun _ => h⟩, ⟨hu, fun ht => (treeLt_asymmetric (hl h) ht).elim⟩⟩
      · exact ⟨⟨hl, fun ht => (treeLt_asymmetric (hu h) ht).elim⟩, ⟨hu, fun _ => h⟩⟩
    refine ⟨b, hSb, ?_⟩
    intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | hx <;> rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨fun h => (irrefl a h).elim, fun h => (treeLt_irrefl b h).elim⟩
    · exact (pair y hy).2
    · exact (pair x hx).1
    · exact hp x hx y hy


private theorem extendInorder {X : Type u} {R : X → X → Prop}
    (irrefl : ∀ a, ¬ R a a)
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    (total : ∀ {a b}, a ≠ b → R a b ∨ R b a)
    {ps : List (X × Node)} (hp : PartialInorder R ps) (a : X) :
    ∃ b, PartialInorder R ((a, b) :: ps) := by
  obtain ⟨b, _, hb⟩ := extendMarked denseAll irrefl (fun {_ _ _} => trans)
    (fun {_ _} => total) hp (fun _ _ => trivial) a
  exact ⟨b, hb⟩

private theorem treeLt_compare {a b : Node} (hne : a ≠ b) : treeLt a b ∨ treeLt b a :=
  (treeLt_total a b).resolve_left hne

private theorem swap_inorder {ps : List (Node × Node)} (h : PartialInorder treeLt ps) :
    PartialInorder treeLt (ps.map Prod.swap) := by
  intro p hp q hq
  obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
  exact (h p' hp' q' hq').symm

private theorem extendRight {ps : List (Node × Node)} (h : PartialInorder treeLt ps) (b : Node) :
    ∃ a, PartialInorder treeLt ((a, b) :: ps) := by
  obtain ⟨a, hnew⟩ := extendInorder treeLt_irrefl (fun {_ _ _} => treeLt_trans)
    (fun {_ _} => treeLt_compare) (swap_inorder h) b
  have hh := swap_inorder hnew
  refine ⟨a, ?_⟩
  simpa [List.map_map, Function.comp_def] using hh

/-- Back-and-forth between the full tree and a nonempty marked dense suborder. -/
theorem exists_markedDenseIso {S : Node → Prop} (H : DenseMarked S) :
    ∃ f : Node → Node, (∀ a, S (f a)) ∧
      (∀ b, S b → ∃ a, f a = b) ∧ (∀ a b, treeLt (f a) (f b) ↔ treeLt a b) := by
  classical
  let default := Classical.choose H.inhabited
  let target (n : Nat) := if S (treeDecode n) then treeDecode n else default
  have targetMarked (n : Nat) : S (target n) := by
    dsimp [target]
    split
    · assumption
    · exact Classical.choose_spec H.inhabited
  let Graph := {ps : List (Node × Node) // PartialInorder treeLt ps ∧ ∀ p ∈ ps, S p.2}
  let forth (ps : Graph) (n : Nat) :=
    extendMarked H treeLt_irrefl (fun {_ _ _} => treeLt_trans)
      (fun {_ _} => treeLt_compare) ps.property.1 ps.property.2 (treeDecode n)
  let back (ps : Graph) (n : Nat) :=
    extendRight (Classical.choose_spec (forth ps n)).2 (target n)
  let add (ps : Graph) (n : Nat) : Graph := by
    let b := Classical.choose (forth ps n)
    let mid := (treeDecode n, b) :: ps.val
    refine ⟨(Classical.choose (back ps n), target n) :: mid, Classical.choose_spec (back ps n), ?_⟩
    intro p h
    rcases List.mem_cons.mp h with rfl | h
    · exact targetMarked n
    · rcases List.mem_cons.mp h with rfl | h
      · exact (Classical.choose_spec (forth ps n)).1
      · exact ps.property.2 p h
  let stage : Nat → Graph :=
    fun n => Nat.rec ⟨[], by simp [PartialInorder]⟩ (fun n ps => add ps n) n
  have included {n m : Nat} (hnm : n ≤ m) {p : Node × Node} (hp : p ∈ (stage n).val) :
      p ∈ (stage m).val := by
    induction hnm with
    | refl => exact hp
    | step _ ih => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ih)
  have forthMem (n : Nat) : ∃ b, (treeDecode n, b) ∈ (stage (n + 1)).val :=
    ⟨Classical.choose (forth (stage n) n), List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
  have backMem (n : Nat) : ∃ a, (a, target n) ∈ (stage (n + 1)).val :=
    ⟨Classical.choose (back (stage n) n), List.mem_cons_self ..⟩
  have left (a : Node) : ∃ b, (a, b) ∈ (stage (treeCode a + 1)).val := by
    simpa only [treeDecode_treeCode] using forthMem (treeCode a)
  have right (b : Node) (hb : S b) : ∃ a, (a, b) ∈ (stage (treeCode b + 1)).val := by
    have ht : target (treeCode b) = b := by simp [target, treeDecode_treeCode, hb]
    simpa only [ht] using backMem (treeCode b)
  let f (a : Node) := Classical.choose (left a)
  have fo (a : Node) : (a, f a) ∈ (stage (treeCode a + 1)).val :=
    Classical.choose_spec (left a)
  have compare {a b x y : Node} (n m : Nat)
      (ha : (a, x) ∈ (stage n).val) (hb : (b, y) ∈ (stage m).val) :
      treeLt x y ↔ treeLt a b :=
    ((stage (max n m)).property.1 _ (included (Nat.le_max_left n m) ha)
      _ (included (Nat.le_max_right n m) hb)).symm
  refine ⟨f, fun a => (stage (treeCode a + 1)).property.2 _ (fo a), ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha⟩ := right b hb
    refine ⟨a, ?_⟩
    rcases treeLt_total (f a) b with he | hl | hr
    · exact he
    · exact (treeLt_irrefl a ((compare (treeCode a + 1) (treeCode b + 1) (fo a) ha).mp hl)).elim
    · exact (treeLt_irrefl a ((compare (treeCode b + 1) (treeCode a + 1) ha (fo a)).mp hr)).elim
  · exact fun a b => compare (treeCode a + 1) (treeCode b + 1) (fo a) (fo b)

/-- Every countably enumerated strict linear order embeds into full binary
tree inorder. A new enumeration stage adds one graph entry. If the element
already occurs, the one-point extension reuses its previous image. -/
theorem exists_treeEmbedding {X : Type u} (E : Enumeration X) (R : X → X → Prop)
    (irrefl : ∀ a, ¬ R a a) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (total : ∀ {a b}, a ≠ b → R a b ∨ R b a) :
    ∃ f : X → List Bool, (∀ {a b}, f a = f b → a = b) ∧
      ∀ a b, R a b ↔ treeLt (f a) (f b) := by
  classical
  let step (ps : {ps : List (X × Node) // PartialInorder R ps}) (n : Nat) :=
    extendInorder irrefl (fun {_ _ _} => trans) (fun {_ _} => total) ps.property (E.get n)
  let stage : Nat → {ps : List (X × Node) // PartialInorder R ps} :=
    fun n => Nat.rec ⟨[], by simp [PartialInorder]⟩
      (fun k ps => ⟨(E.get k, Classical.choose (step ps k)) :: ps.val,
        Classical.choose_spec (step ps k)⟩) n
  let image (n : Nat) := Classical.choose (step (stage n) n)
  have included {n m : Nat} (h : n ≤ m) {p : X × Node}
      (hp : p ∈ (stage n).val) : p ∈ (stage m).val := by
    induction h with
    | refl => exact hp
    | step h ih => exact List.mem_cons_of_mem _ ih
  have atStage (n : Nat) : (E.get n, image n) ∈ (stage (n + 1)).val :=
    List.mem_cons_self ..
  let index (a : X) := Classical.choose (E.covers a)
  let f (a : X) := image (index a)
  have memAt (a : X) : (a, f a) ∈ (stage (index a + 1)).val := by
    have ha := atStage (index a)
    have he : E.get (index a) = a := Classical.choose_spec (E.covers a)
    rw [he] at ha
    exact ha
  have reflects (a b : X) : R a b ↔ treeLt (f a) (f b) := by
    let n := max (index a + 1) (index b + 1)
    have ha := included (Nat.le_max_left (index a + 1) (index b + 1)) (memAt a)
    have hb := included (Nat.le_max_right (index a + 1) (index b + 1)) (memAt b)
    exact (stage n).property _ ha _ hb
  refine ⟨f, ?_, reflects⟩
  intro a b he
  by_cases hab : a = b
  · exact hab
  · rcases total hab with h | h
    · have ht := (reflects a b).mp h
      rw [he] at ht
      exact False.elim (treeLt_irrefl _ ht)
    · have ht := (reflects b a).mp h
      rw [he] at ht
      exact False.elim (treeLt_irrefl _ ht)

/-- A satisfiable B1–B10 input has a model with regular protected chains
whose linear extension is represented by binary tree inorder. Restricting
the image to the protected elements supplies the marked source nodes. -/
theorem satisfiable_iff_inorderModel (I : NormalForm.Input) :
    NormalForm.Satisfiable.{u} I ↔
      ∃ (M : ColoredOrder.{u} I.colors) (_ : Models I M)
        (E : LinearExtension M) (f : M.Domain → List Bool),
        DenseProtectedChains I M ∧ (∀ {a b}, f a = f b → a = b) ∧
        ∀ a b, E.lt a b ↔ treeLt (f a) (f b) := by
  constructor
  · intro h
    obtain ⟨M, hM, ⟨enum⟩⟩ := (satisfiable_iff_enumerated I).mp h
    let M' := densify I M
    obtain ⟨E⟩ := exists_linearExtension M'
    obtain ⟨f, hf, ho⟩ := exists_treeEmbedding (densifyEnumeration enum) E.lt
      E.irrefl (fun {_ _ _} => E.trans) (fun {_ _} => E.total)
    exact ⟨M', densify_models hM, E, f, densify_regular, hf, ho⟩
  · rintro ⟨M, hM, _, _, _, _, _⟩
    exact ⟨M, hM⟩


end FO2PO.ModelPrep

namespace FO2PO.ProtectedChainPlan

open NormalForm ModelPrep TreeRegisters

universe u

private noncomputable def modelLabel {I : NormalForm.Input} {M : ColoredOrder I.colors}
    (f : M.Domain → Node) (u : Node) : Label I := by
  classical
  exact if h : ∃ a, chainSpecified I (M.color a) ∧ f a = u
    then (M.color (Classical.choose h)).castAdd 1
    else ⟨I.colors, Nat.lt_succ_self _⟩

private theorem modelLabel_iff {I : NormalForm.Input} {M : ColoredOrder I.colors}
    {f : M.Domain → Node} (hf : ∀ {a b}, f a = f b → a = b)
    (t : Fin I.colors) (u : Node) :
    hasColor t (modelLabel f u) = true ↔
      chainSpecified I t ∧ ∃ a, M.color a = t ∧ f a = u := by
  classical
  by_cases h : ∃ a, chainSpecified I (M.color a) ∧ f a = u
  · let a := Classical.choose h
    have ha : chainSpecified I (M.color a) ∧ f a = u := Classical.choose_spec h
    have hl : modelLabel f u = (M.color a).castAdd 1 := by simp [modelLabel, h, a]
    rw [hl]
    change ((M.color a).val == t.val) = true ↔ _
    rw [beq_iff_eq]
    constructor
    · intro ht
      have he : M.color a = t := Fin.ext ht
      exact ⟨he ▸ ha.1, ⟨a, he, ha.2⟩⟩
    · rintro ⟨_, b, hb, hbu⟩
      have hab : a = b := hf (ha.2.trans hbu.symm)
      exact congrArg Fin.val (hab ▸ hb)
  · have hl : modelLabel f u = ⟨I.colors, Nat.lt_succ_self _⟩ := by simp [modelLabel, h]
    rw [hl]
    change (I.colors == t.val) = true ↔ _
    rw [beq_iff_eq]
    constructor
    · intro he
      exact (Nat.ne_of_lt t.isLt he.symm).elim
    · rintro ⟨ht, a, ha, hfa⟩
      exact (h ⟨a, ha.symm ▸ ht, hfa⟩).elim

theorem reflects_protected_order {I : NormalForm.Input}
    {M : ColoredOrder I.colors} (hM : Models I M) (E : LinearExtension M)
    {t : Fin I.colors} (ht : chainSpecified I t)
    {x y : M.Domain} (hx : M.color x = t) (hy : M.color y = t) (hxy : E.lt x y) :
    M.lt x y := by
  rcases (LinearExtension.protectedChain hM t).total ⟨ht, hx⟩ ⟨ht, hy⟩ with he | h | h
  · exact (E.irrefl y (he ▸ hxy)).elim
  · exact h
  · exact (E.irrefl x (E.trans hxy (E.extendsOrder h))).elim

/-- A regular model gives precisely the protected marks of a chain projection.
The inorder coordinates themselves serve as ranks. Query annotations are
arbitrary at this point. -/
theorem exists_projectedChains {I : NormalForm.Input} {M : ColoredOrder.{u} I.colors}
    (hM : Models I M) (hreg : DenseProtectedChains I M) (E : LinearExtension M)
    (f : M.Domain → Node) (hf : ∀ {a b}, f a = f b → a = b)
    (horder : ∀ a b, E.lt a b ↔ treeLt (f a) (f b))
    (annotations : Node → Fin (Slots I) → QueryAllocation.Annotation) :
    ∃ (kind : Fin I.colors → Shape) (q : Node → State I),
      ChainProjection I kind q (fun u _ => u) ∧
      ∀ t u, marked q t u ↔ chainSpecified I t ∧ ∃ a, M.color a = t ∧ f a = u := by
  classical
  let q : Node → State I := fun u => QueryAllocation.state (modelLabel f u) (annotations u)
  have hm (t : Fin I.colors) (u : Node) :
      marked q t u ↔ chainSpecified I t ∧ ∃ a, M.color a = t ∧ f a = u := by
    simpa only [marked, q, QueryAllocation.source_state] using modelLabel_iff hf t u
  let hasPoint (t : Fin I.colors) := chainSpecified I t ∧ ∃ a, M.color a = t
  let atMostOne (t : Fin I.colors) :=
    ∀ a b : M.Domain, M.color a = t → M.color b = t → a = b
  let kind (t : Fin I.colors) :=
    if hasPoint t then if atMostOne t then Shape.singleton else Shape.dense else Shape.empty
  have singleton_of_b1 (t : Fin I.colors) (h : .b1 t ∈ I.clauses) : atMostOne t :=
    fun a b ha hb => hM _ h a b ha hb
  refine ⟨kind, q, ?_, hm⟩
  constructor
  · intro t
    by_cases hp : hasPoint t
    · exact ⟨Or.inl hp.1, fun hc => by simp [kind, hp, singleton_of_b1 t hc]⟩
    · simp [kind, hp]
  · intro t
    by_cases hp : hasPoint t
    · obtain ⟨ht, a, ha⟩ := hp
      have hpa : hasPoint t := ⟨ht, a, ha⟩
      have hmarked : ∃ x, marked q t x := ⟨f a, (hm t _).mpr ⟨ht, a, ha, rfl⟩⟩
      by_cases hs : atMostOne t
      · have hk : kind t = .singleton := by simp [kind, hpa, hs]
        rw [hk]
        refine ⟨hmarked, ?_⟩
        intro x y hx hy
        obtain ⟨_, b, hb, rfl⟩ := (hm t x).mp hx
        obtain ⟨_, c, hc, rfl⟩ := (hm t y).mp hy
        rw [hs b c hb hc]
      · have hk : kind t = .dense := by simp [kind, hpa, hs]
        rw [hk]
        obtain ⟨hmin, hmax, hdense⟩ := (hreg t ht).resolve_left hs
        refine ⟨hmarked, ?_, ?_⟩
        · intro x hx
          obtain ⟨_, b, hb, rfl⟩ := (hm t x).mp hx
          obtain ⟨c, hc, hcb⟩ := hmin b hb
          obtain ⟨d, hd, hbd⟩ := hmax b hb
          exact ⟨⟨f c, (hm t _).mpr ⟨ht, c, hc, rfl⟩, (horder _ _).mp (E.extendsOrder hcb)⟩,
            ⟨f d, (hm t _).mpr ⟨ht, d, hd, rfl⟩, (horder _ _).mp (E.extendsOrder hbd)⟩⟩
        · intro x y hx hy hxy
          obtain ⟨_, b, hb, rfl⟩ := (hm t x).mp hx
          obtain ⟨_, c, hc, rfl⟩ := (hm t y).mp hy
          have hbc := reflects_protected_order hM E ht hb hc ((horder _ _).mpr hxy)
          obtain ⟨d, hd, hbd, hdc⟩ := hdense b c hb hc hbc
          exact ⟨f d, (hm t _).mpr ⟨ht, d, hd, rfl⟩,
            (horder _ _).mp (E.extendsOrder hbd), (horder _ _).mp (E.extendsOrder hdc)⟩
    · have hk : kind t = .empty := by simp [kind, hp]
      rw [hk]
      intro x hx
      exact hp ((hm t x).mp hx |>.imp_right (fun ⟨a, ha, _⟩ => ⟨a, ha⟩))
  · intro t x y _ _ hxy
    exact hxy
  · intro t x hx xs hc
    obtain ⟨_, a, ha, _⟩ := (hm t x).mp hx
    exact ha ▸ hM _ hc a
  · intro xs hc hx
    obtain ⟨a, ha⟩ := hM _ hc
    exact ⟨M.color a, ha, f a, (hm _ _).mpr ⟨hx _ ha, a, rfl, rfl⟩⟩

/-- The chain projection and the profile certificate are extracted from the
same model and the same linear extension. -/
theorem protected_sat_iff_marked_certificate (I : NormalForm.Input)
    (hprot : ProtectedEntanglement I) :
    NormalForm.Satisfiable.{u} I ↔
      ∃ (M : ColoredOrder.{u} I.colors) (hM : Models I M)
        (E : LinearExtension M) (f : M.Domain → Node)
        (kind : Fin I.colors → Shape) (q : Node → State I),
        (∀ {a b}, f a = f b → a = b) ∧
        (∀ a b, E.lt a b ↔ treeLt (f a) (f b)) ∧
        ChainProjection I kind q (fun u _ => u) ∧
        (∀ t u, marked q t u ↔ ∃ a, (LinearExtension.protectedChain hM t).mem a ∧ f a = u) ∧
        Nonempty (ProfileCertificate I M.Domain (Fin I.colors)
          (fun t => (LinearExtension.protectedChain hM t).Point)) := by
  constructor
  · intro h
    obtain ⟨M, hM, E, f, hreg, hf, horder⟩ := (satisfiable_iff_inorderModel I).mp h
    let blank : QueryAllocation.Annotation := ⟨.here, false, false, false, false, false, false⟩
    obtain ⟨kind, q, proj, hmark⟩ :=
      exists_projectedChains hM hreg E f hf horder (fun _ _ => blank)
    refine ⟨M, hM, E, f, kind, q, hf, horder, proj, ?_, ⟨E.extract hM hprot⟩⟩
    intro t u
    rw [hmark]
    constructor
    · rintro ⟨ht, a, ha, rfl⟩
      exact ⟨a, ⟨ht, ha⟩, rfl⟩
    · rintro ⟨a, ⟨ht, ha⟩, rfl⟩
      exact ⟨ht, a, ha, rfl⟩
  · rintro ⟨M, hM, _, _, _, _, _, _, _, _, _⟩
    exact ⟨M, hM⟩

end FO2PO.ProtectedChainPlan

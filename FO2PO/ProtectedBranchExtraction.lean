import FO2PO.ProtectedBranchGeneration
import FO2PO.TreeQueryRealization
import FO2PO.FiniteCutNames

/-! Finite profile classes and the extrema that supply their named bounds. -/
namespace FO2PO.ProtectedBranchExtraction

open NormalForm ModelPrep Cuts OrbitPairs TreeQueries TreeRegisters TreeQueryCompiler
open CountableOrderCompletion ProtectedCutPlan ProtectedBranchGeneration
open MixedProtectedWitnesses FreeOrbitBounds Reconstruction
open QueryAllocation
open Separators (aboveSet belowSet profileIndex same_profile_of_profileIndex_eq)

variable {J : Input} {M : ColoredOrder J.colors}

abbrev Class (k : Nat) := Fin (classLimit k)

noncomputable def classOf (M : ColoredOrder k) (x : M.Domain) : Class k :=
  pairIndex (M.color x) (profileIndex M x)

def classAxis (t : Class k) : Fin k := (pairIndices (a := k) (b := 2 * k + 1) t).1

theorem classOf_axis (M : ColoredOrder k) (x : M.Domain) : classAxis (classOf M x) = M.color x := by
  simp [classAxis, classOf, pairIndices_index]

def InClass (J : Input) (M : ColoredOrder J.colors) (t : Class J.colors) (x : M.Domain) : Prop :=
  chainSpecified J (M.color x) ∧ classOf M x = t

private theorem inClass_profile (hM : Models J M) {t : Class J.colors} {a b : M.Domain}
    (ha : InClass J M t a) (hb : InClass J M t b) :
    (∀ c, aboveSet M a c ↔ aboveSet M b c) ∧ (∀ c, belowSet M a c ↔ belowSet M b c) := by
  have CA : M.color a = classAxis t := by rw [← ha.2, classOf_axis]
  have CB : M.color b = classAxis t := by rw [← hb.2, classOf_axis]
  have equal : classOf M a = classOf M b := ha.2.trans hb.2.symm
  have ranked := congrArg Prod.snd (congrArg (pairIndices (a := J.colors) (b := 2 * J.colors + 1)) equal)
  simp only [classOf, pairIndices_index] at ranked
  apply same_profile_of_profileIndex_eq (LinearExtension.protectedChain hM (classAxis t))
    ⟨CA ▸ ha.1, CA⟩ ⟨CB ▸ hb.1, CB⟩ ranked

/-- Every model uses at most the class slots enumerated by the branch
generator. Unoccupied slots can be given the empty upper and lower tables. -/
noncomputable def classLabel (M : ColoredOrder J.colors) (t : Class J.colors) : Label J.colors J.colors := by
  classical
  exact if h : ∃ a, InClass J M t a then
    ⟨classAxis t, fun c => decide (aboveSet M (Classical.choose h) c),
      fun c => decide (belowSet M (Classical.choose h) c)⟩
  else ⟨classAxis t, fun _ => false, fun _ => false⟩

@[simp] theorem classLabel_axis (M : ColoredOrder J.colors) (t : Class J.colors) :
    (classLabel M t).axis = classAxis t := by
  classical
  simp only [classLabel]
  split <;> rfl

theorem classLabel_at (hM : Models J M) {t : Class J.colors} {a : M.Domain}
    (ha : InClass J M t a) :
    (classLabel M t).axis = M.color a ∧
      (∀ c, (classLabel M t).above c = true ↔ aboveSet M a c) ∧
      (∀ c, (classLabel M t).below c = true ↔ belowSet M a c) := by
  classical
  refine ⟨by rw [classLabel_axis, ← ha.2, classOf_axis], ?_⟩
  have present : ∃ x, InClass J M t x := ⟨a, ha⟩
  have profile := inClass_profile hM (Classical.choose_spec present) ha
  simpa only [classLabel, dite_eq_left present, decide_eq_true_eq] using profile

private theorem cut_le_iff (S : Chain M) {a b : S.Cut} :
    S.cutOrder.le a b ↔ Included a.val b.val := by
  constructor
  · rintro (rfl | h)
    · exact fun {_} hs => hs
    · exact h.1
  · intro inc
    rcases S.cutOrder.total a b with eq | lt | gt
    · exact Or.inl eq
    · exact Or.inr lt
    · obtain ⟨_, u, ha, hb⟩ := gt
      exact (hb (inc (x := u) ha)).elim

/-- The union and intersection give exact bounds on the actual cut axis.
The flag records whether one of the profiles has exactly that cut. -/
theorem exact_cut_bound (S : Chain M) (P : S.Cut → Prop) (upper : Bool) :
    ∃ b : Summary S.Cut, ExactBound (orientedOrder (!upper) S.cutOrder) P b := by
  classical
  cases upper
  · let C : S.Cut := ⟨fun x => ∀ c, P c → c.val x, fun {_ _} lt h c hc =>
      c.property lt (h c hc)⟩
    refine ⟨⟨C, decide (P C)⟩, ?_, ?_, decide_eq_true_iff⟩
    · intro x hx
      have h := (cut_le_iff S).mpr (show Included C.val x.val from fun {_} hc => hc x hx)
      exact h.elim (fun e => Or.inl e.symm) Or.inr
    · intro x hx
      have h := (cut_le_iff S).mpr (show Included x.val C.val from fun {_} hm c hc =>
        (cut_le_iff S).mp ((hx c hc).elim (fun e => Or.inl e.symm) Or.inr) hm)
      exact h.elim (fun e => Or.inl e.symm) Or.inr
  · let C : S.Cut := ⟨fun x => ∃ c, P c ∧ c.val x, fun {_ _} lt ⟨c, hc, h⟩ =>
      ⟨c, hc, c.property lt h⟩⟩
    refine ⟨⟨C, decide (P C)⟩, ?_, ?_, decide_eq_true_iff⟩
    · intro x hx
      exact (cut_le_iff S).mpr (fun {_} h => ⟨x, hx, h⟩)
    · intro x hx
      exact (cut_le_iff S).mpr (fun {_} ⟨c, hc, h⟩ => (cut_le_iff S).mp (hx c hc) h)

/-- A bounded data representation of the precedence order. The chosen
subtree leaves room for fixed sentinels on both sides. -/
theorem bounded_precedence (enum : Enumeration M.Domain) (prec : LinearExtension M) :
    ∃ f : M.Domain → DataValue,
      (∀ a b, prec.lt a b ↔ order.lt (f a) (f b)) ∧
      ∀ a, order.lt (principal [false]) (f a) ∧ order.lt (f a) (principal []) := by
  obtain ⟨embed, _, compares⟩ := exists_treeEmbedding enum prec.lt prec.irrefl prec.trans prec.total
  refine ⟨fun a => principal ([false, true] ++ embed a), ?_, ?_⟩
  · intro a b
    rw [principal_lt_iff, compares]
    rfl
  · intro a
    exact ⟨principal_lt_iff.mpr (treeLt_right_subtree [false] (embed a)),
      principal_lt_iff.mpr (treeLt_left_subtree [] (true :: embed a))⟩

theorem exact_precedence_bound (P : DataValue → Prop) (present : ∃ x, P x)
    (lo hi : DataValue) (domain : ∀ x, P x → order.le lo x ∧ order.le x hi)
    (upper : Bool) : ∃ b : Summary DataValue, ExactBound (orientedOrder (!upper) order) P b := by
  classical
  cases upper
  · obtain ⟨l, bound, greatest⟩ := exists_inf present ⟨lo, fun x hx => (domain x hx).1⟩
    refine ⟨⟨l, decide (P l)⟩, ?_, ?_, decide_eq_true_iff⟩
    · intro x hx
      exact (bound x hx).elim (fun e => Or.inl e.symm) Or.inr
    · intro x hx
      have h := greatest x fun t ht => (hx t ht).elim (fun e => Or.inl e.symm) Or.inr
      exact h.elim (fun e => Or.inl e.symm) Or.inr
  · obtain ⟨h, bound, least⟩ := exists_sup present ⟨hi, fun x hx => (domain x hx).2⟩
    exact ⟨⟨h, decide (P h)⟩, bound, least, decide_eq_true_iff⟩

/-- The cut and precedence extrema for each occupied class. -/
structure ClassExtrema (hM : Models J M) (f : M.Domain → DataValue) (t : Class J.colors) (upper : Bool) where
  precedence : Summary DataValue
  lo : (i : Fin J.colors) → Summary (LinearExtension.protectedChain hM i).Cut
  hi : (i : Fin J.colors) → Summary (LinearExtension.protectedChain hM i).Cut
  exactPrec : ExactBound (orientedOrder (!upper) order) (image (InClass J M t) f) precedence
  exactLo : ∀ i,
    let S := LinearExtension.protectedChain hM i
    ExactBound (orientedOrder (!upper) S.cutOrder)
      (image (InClass J M t) (fun a => (⟨S.lo a, S.lo_initial a⟩ : S.Cut))) (lo i)
  exactHi : ∀ i,
    let S := LinearExtension.protectedChain hM i
    ExactBound (orientedOrder (!upper) S.cutOrder)
      (image (InClass J M t) (fun a => (⟨S.hi a, S.hi_initial a⟩ : S.Cut))) (hi i)

theorem exists_class_extrema (hM : Models J M) (f : M.Domain → DataValue)
    (lo hi : DataValue) (range : ∀ a, order.le lo (f a) ∧ order.le (f a) hi)
    (t : Class J.colors) (present : ∃ a, InClass J M t a) (upper : Bool) :
    Nonempty (ClassExtrema hM f t upper) := by
  classical
  have existsPrec : ∃ x, image (InClass J M t) f x := by
    obtain ⟨a, ha⟩ := present
    exact ⟨f a, a, ha, rfl⟩
  obtain ⟨p, exactP⟩ := exact_precedence_bound (image (InClass J M t) f) existsPrec lo hi
    (by rintro _ ⟨a, _, rfl⟩; exact range a) upper
  let ELo (i : Fin J.colors) :=
    let S := LinearExtension.protectedChain hM i
    exact_cut_bound S (image (InClass J M t) (fun a => (⟨S.lo a, S.lo_initial a⟩ : S.Cut))) upper
  let EHi (i : Fin J.colors) :=
    let S := LinearExtension.protectedChain hM i
    exact_cut_bound S (image (InClass J M t) (fun a => (⟨S.hi a, S.hi_initial a⟩ : S.Cut))) upper
  exact ⟨⟨p, fun i => Classical.choose (ELo i), fun i => Classical.choose (EHi i), exactP,
    fun i => Classical.choose_spec (ELo i), fun i => Classical.choose_spec (EHi i)⟩⟩

private theorem strict_separator (L R : DataValue → Prop) (present : ∃ x, L x)
    (upper : ∃ h, ∀ x, L x → order.le x h)
    (separated : ∀ x y, L x → R y → order.lt x y) :
    ∃ (pivot : DataValue) (strictLeft : Bool),
      (∀ x, L x → if strictLeft then order.lt x pivot else order.le x pivot) ∧
      ∀ y, R y → if strictLeft then order.le pivot y else order.lt pivot y := by
  classical
  obtain ⟨pivot, bound, least⟩ := exists_sup present upper
  have lower (y : DataValue) (hy : R y) : order.le pivot y :=
    least y fun x hx => Or.inr (separated x y hx hy)
  by_cases rightHit : R pivot
  · exact ⟨pivot, true, fun x hx => separated x pivot hx rightHit, lower⟩
  · refine ⟨pivot, false, bound, fun y hy => ?_⟩
    rcases lower y hy with eq | lt
    · exact (rightHit (eq.symm ▸ hy)).elim
    · exact lt

open Separators (RectLeft RectRight RectSep)

structure RectangleExtrema (hM : Models J M) (E : LinearExtension M)
    (f : M.Domain → DataValue) (p r : Fin J.colors) where
  cuts : RectSep (E.data hM) p r
  initial : ∀ i,
    let S := LinearExtension.protectedChain hM i
    S.Initial (cuts.sepLo i) ∧ S.Initial (cuts.sepHi i) ∧
      S.Initial (cuts.sepWLeft i) ∧ S.Initial (cuts.sepWRight i)
  precedence : DataValue
  strictLeft : Bool
  left : ∀ a, RectLeft (E.data hM) p a →
    if strictLeft then order.lt (f a) precedence else order.le (f a) precedence
  right : ∀ b, RectRight (E.data hM) r b →
    if strictLeft then order.le precedence (f b) else order.lt precedence (f b)

theorem exists_rectangle_extrema (hM : Models J M) (E : LinearExtension M)
    (f : M.Domain → DataValue) (respects : ∀ a b, E.lt a b ↔ order.lt (f a) (f b))
    (hi : DataValue) (bounded : ∀ a, order.le (f a) hi)
    (p r : Fin J.colors) (forced : Clause.b3 p r ∈ J.clauses)
    (left : ∃ a, RectLeft (E.data hM) p a) :
    Nonempty (RectangleExtrema hM E f p r) := by
  have all (a b : M.Domain) (ha : RectLeft (E.data hM) p a) (hb : RectRight (E.data hM) r b) :
      (E.data hM).Q a b :=
    E.actual_Q hM (E.forced_actual hM ⟨p, r, ha, hb, forced⟩)
  obtain ⟨cut, initial⟩ := Separators.rect_separated_initial_cuts (LinearExtension.protectedChain hM)
    (E.data hM) (fun a i => (LinearExtension.protectedChain hM i).lo_initial a)
    (fun a i => (LinearExtension.protectedChain hM i).hi_initial a) all
  let L := image (RectLeft (E.data hM) p) f
  let R := image (RectRight (E.data hM) r) f
  have someL : ∃ x, L x := by
    obtain ⟨a, ha⟩ := left
    exact ⟨f a, a, ha, rfl⟩
  obtain ⟨pivot, strict, hl, hr⟩ := strict_separator L R someL
    ⟨hi, by rintro _ ⟨a, _, rfl⟩; exact bounded a⟩ (by
      rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact (respects a b).mp (all a b ha hb).2.2.2)
  exact ⟨⟨cut, initial, pivot, strict, fun a ha => hl (f a) ⟨a, ha, rfl⟩,
    fun b hb => hr (f b) ⟨b, hb, rfl⟩⟩⟩

inductive ModelRectangle (hM : Models J M) (E : LinearExtension M) (f : M.Domain → DataValue)
    (p r : Fin J.colors) where
  | inactive (absent : Clause.b3 p r ∉ J.clauses)
  | emptyLeft (absent : ∀ a, ¬ RectLeft (E.data hM) p a)
  | emptyRight (absent : ∀ b, ¬ RectRight (E.data hM) r b)
  | separated (bounds : RectangleExtrema hM E f p r)

structure ModelBranchData (hM : Models J M) (E : LinearExtension M) where
  precedence : M.Domain → DataValue
  respects : ∀ a b, E.lt a b ↔ order.lt (precedence a) (precedence b)
  bounded : ∀ a, order.lt (principal [false]) (precedence a) ∧ order.lt (precedence a) (principal [])
  extrema : (t : Class J.colors) → (upper : Bool) → Option (ClassExtrema hM precedence t upper)
  occupied : ∀ t upper, (extrema t upper).isSome = true ↔ ∃ a, InClass J M t a
  rectangles : ∀ p r, ModelRectangle hM E precedence p r

theorem exists_model_branch_data (hM : Models J M) (E : LinearExtension M) (enum : Enumeration M.Domain) :
    Nonempty (ModelBranchData hM E) := by
  classical
  obtain ⟨prec, cmp, bounded⟩ := bounded_precedence enum E
  let extrema (t : Class J.colors) (upper : Bool) : Option (ClassExtrema hM prec t upper) :=
    if present : ∃ a, InClass J M t a then some (Classical.choice
      (exists_class_extrema hM prec _ _ (fun a => ⟨Or.inr (bounded a).1, Or.inr (bounded a).2⟩)
        t present upper))
    else none
  refine ⟨⟨prec, cmp, bounded, extrema, ?_, ?_⟩⟩
  · intro t upper
    by_cases present : ∃ a, InClass J M t a <;> simp [extrema, present]
  · intro p r
    by_cases forced : Clause.b3 p r ∈ J.clauses
    · by_cases left : ∃ a, RectLeft (E.data hM) p a
      · by_cases right : ∃ b, RectRight (E.data hM) r b
        · exact .separated (Classical.choice (exists_rectangle_extrema hM E prec cmp _
            (fun a => Or.inr (bounded a).2) p r forced left))
        · exact .emptyRight (fun b hb => right ⟨b, hb⟩)
      · exact .emptyLeft (fun a ha => left ⟨a, ha⟩)
    · exact .inactive forced

namespace ModelBranchData

variable {hM : Models J M} {E : LinearExtension M} (D : ModelBranchData hM E)

abbrev NameCount (k : Nat) := nameLimit k (classLimit k)

private def emptyCut (i : Fin J.colors) : (LinearExtension.protectedChain hM i).Cut :=
  ⟨fun _ => False, fun {_ _} _ h => h⟩

private def classCutSide (i : Fin J.colors) (t : Class J.colors) (upper high : Bool) :
    (LinearExtension.protectedChain hM i).Cut :=
  match D.extrema t upper with
  | none => emptyCut i
  | some b => if high then (b.hi i).bound else (b.lo i).bound

private def classCut (i : Fin J.colors) (t : Class J.colors) (code : Fin 4) :
    (LinearExtension.protectedChain hM i).Cut :=
  D.classCutSide i t (code.val ≥ 2) (code.val % 2 = 1)

private def rectCut (i p r : Fin J.colors) (code : Fin 4) :
    (LinearExtension.protectedChain hM i).Cut :=
  match D.rectangles p r with
  | .separated b =>
    if code = 0 then ⟨b.cuts.sepLo i, (b.initial i).1⟩
    else if code = 1 then ⟨b.cuts.sepHi i, (b.initial i).2.1⟩
    else if code = 2 then ⟨b.cuts.sepWLeft i, (b.initial i).2.2.1⟩
    else ⟨b.cuts.sepWRight i, (b.initial i).2.2.2⟩
  | _ => emptyCut i

/-- Four class extrema and four rectangle bounds contribute at most this
many entries per cut axis, counting repeats and unused slots. -/
def requiredCuts (i : Fin J.colors) : List (LinearExtension.protectedChain hM i).Cut :=
  List.ofFn (fun t : Fin (classLimit J.colors * 4) =>
    D.classCut i (pairIndices t).1 (pairIndices t).2) ++
  List.ofFn (fun t : Fin ((J.colors * J.colors) * 4) =>
    let (pair, code) := pairIndices t
    let (p, r) := pairIndices pair
    D.rectCut i p r code)

theorem requiredCuts_length (i : Fin J.colors) :
    (D.requiredCuts i).length = classLimit J.colors * 4 + (J.colors * J.colors) * 4 := by
  simp [requiredCuts]

theorem requiredCuts_class {t : Class J.colors} {upper : Bool}
    {b : ClassExtrema hM D.precedence t upper} (ext : D.extrema t upper = some b) (i : Fin J.colors) :
    (b.lo i).bound ∈ D.requiredCuts i ∧ (b.hi i).bound ∈ D.requiredCuts i := by
  have listed (j : Fin 4) : D.classCut i t j ∈ D.requiredCuts i := by
    refine List.mem_append_left _ (List.mem_ofFn.mpr ⟨pairIndex t j, ?_⟩)
    have e : pairIndices (pairIndex t j) = (t, j) := pairIndices_index ..
    change D.classCut i (pairIndices (pairIndex t j)).1 (pairIndices (pairIndex t j)).2 = _
    rw [e]
  constructor
  · have h : D.classCutSide i t upper false ∈ D.requiredCuts i := by
      cases upper
      · exact listed 0
      · exact listed 2
    simpa only [classCutSide, ext, Bool.false_eq_true, ite_false] using h
  · have h : D.classCutSide i t upper true ∈ D.requiredCuts i := by
      cases upper
      · exact listed 1
      · exact listed 3
    simpa only [classCutSide, ext, ite_true] using h

theorem requiredCuts_rectangle {p r : Fin J.colors} {b : RectangleExtrema hM E D.precedence p r}
    (rect : D.rectangles p r = .separated b) (i : Fin J.colors) :
    (⟨b.cuts.sepLo i, (b.initial i).1⟩ : (LinearExtension.protectedChain hM i).Cut) ∈ D.requiredCuts i ∧
      (⟨b.cuts.sepHi i, (b.initial i).2.1⟩ : (LinearExtension.protectedChain hM i).Cut) ∈ D.requiredCuts i ∧
      (⟨b.cuts.sepWLeft i, (b.initial i).2.2.1⟩ : (LinearExtension.protectedChain hM i).Cut) ∈ D.requiredCuts i ∧
      (⟨b.cuts.sepWRight i, (b.initial i).2.2.2⟩ : (LinearExtension.protectedChain hM i).Cut) ∈ D.requiredCuts i := by
  have all (j : Fin 4) : D.rectCut i p r j ∈ D.requiredCuts i :=
    List.mem_append_right _ (List.mem_ofFn.mpr ⟨pairIndex (pairIndex p r) j, by simp [pairIndices_index]⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm := all 0; rw [rectCut, rect] at hm; exact hm
  · have hm := all 1; rw [rectCut, rect] at hm; exact hm
  · have hm := all 2; rw [rectCut, rect] at hm; exact hm
  · have hm := all 3; rw [rectCut, rect] at hm; exact hm

private def classPrecedence (t : Class J.colors) (upper : Bool) : DataValue :=
  match D.extrema t upper with
  | some b => b.precedence.bound
  | none => principal []

def requiredPrecedence : List DataValue :=
  List.ofFn (fun t : Fin (classLimit J.colors * 2) =>
    let (t, side) := pairIndices t
    D.classPrecedence t (side == 1)) ++
  List.ofFn (fun t : Fin (J.colors * J.colors) =>
    let (p, r) := pairIndices t
    match D.rectangles p r with
    | .separated b => b.precedence
    | _ => principal [])

theorem requiredPrecedence_class {t : Class J.colors} {upper : Bool}
    {b : ClassExtrema hM D.precedence t upper} (ext : D.extrema t upper = some b) :
    b.precedence.bound ∈ D.requiredPrecedence := by
  let j : Fin 2 := if upper then 1 else 0
  refine List.mem_append_left _ (List.mem_ofFn.mpr ⟨pairIndex t j, ?_⟩)
  have e : pairIndices (pairIndex t j) = (t, j) := pairIndices_index ..
  rw [e]
  have eq : (j == 1) = upper := by cases upper <;> rfl
  change D.classPrecedence t (j == 1) = _
  rw [eq, classPrecedence, ext]

theorem requiredPrecedence_rectangle {p r : Fin J.colors} {b : RectangleExtrema hM E D.precedence p r}
    (rect : D.rectangles p r = .separated b) : b.precedence ∈ D.requiredPrecedence := by
  refine List.mem_append_right _ (List.mem_ofFn.mpr ⟨pairIndex p r, ?_⟩)
  have e : pairIndices (pairIndex p r) = (p, r) := pairIndices_index ..
  rw [e]
  change (match D.rectangles p r with | .separated b => b.precedence | _ => principal []) = _
  rw [rect]

private theorem fresh_value (xs : List DataValue) : ∃ x, x ∉ xs := by
  have above (xs : List DataValue) : ∃ x, ∀ y ∈ xs, order.lt y x := by
    induction xs with
    | nil => exact ⟨principal [], by simp⟩
    | cons y ys ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨p, hp⟩ := exists_principal_above (order.high y z)
      refine ⟨principal p, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact order.lt_of_le_lt (order.left_le_high _ _) hp
      · exact order.trans (hz w hw) (order.lt_of_le_lt (order.right_le_high _ _) hp)
  obtain ⟨x, hx⟩ := above xs
  exact ⟨x, fun h => order.irrefl _ (hx x h)⟩

theorem exists_precedence_names :
    ∃ names : Fin (NameCount J.colors) → DataValue,
      (∀ i j, i.val < j.val → order.lt (names i) (names j)) ∧
      ∀ p ∈ D.requiredPrecedence, ∃ n, names n = p := by
  apply FiniteCutNames.exists_sorted_names order fresh_value
  simp only [requiredPrecedence, List.length_append, List.length_ofFn]
  unfold NameCount nameLimit
  have eq : 8 * J.colors * J.colors = 8 * (J.colors * J.colors) := Nat.mul_assoc ..
  rw [eq]
  omega

theorem exists_dense_axis_names (i : Fin J.colors)
    (encode : (LinearExtension.protectedChain hM i).Cut → CutOrbits.TreeCut) :
    ∃ names : Fin (NameCount J.colors) → CutOrbits.TreeCut,
      CutOrbits.StrictSorted names ∧ CutSlots.Paired names ∧
      ∀ C ∈ D.requiredCuts i, ∃ j, names j = encode C := by
  have h : 2 + 2 * ((D.requiredCuts i).map encode).length ≤ NameCount J.colors := by
    have eq : 8 * J.colors * J.colors = 8 * (J.colors * J.colors) := Nat.mul_assoc ..
    rw [List.length_map, requiredCuts_length]
    unfold NameCount nameLimit
    rw [eq]
    omega
  obtain ⟨names, sorted, paired, located⟩ :=
    FiniteCutNames.exists_paired_names ((D.requiredCuts i).map encode) _ h
  exact ⟨names, sorted, paired, fun C hc => located _ (List.mem_map.mpr ⟨C, hc, rfl⟩)⟩

end ModelBranchData

open ModelBranchData (NameCount)

structure ChainPresentation (S : Chain M) where
  point : Node → S.Point
  onto : ∀ p, ∃ u, point u = p
  order : ∀ u v, M.lt (point u).val (point v).val ↔ treeLt u v

def ChainPresentation.pull {S : Chain M} (P : ChainPresentation S) (C : S.Cut) :
    CutOrbits.TreeCut :=
  ⟨fun x => C.val (P.point x), fun {_ _} lt hx => C.property ((P.order ..).mpr lt) hx⟩

def ChainPresentation.push {S : Chain M} (P : ChainPresentation S) (C : CutOrbits.TreeCut) :
    S.Cut :=
  ⟨fun x => ∃ u, P.point u = x ∧ C.val u, by
    rintro x _ lt ⟨v, rfl, hv⟩
    obtain ⟨u, rfl⟩ := P.onto x
    exact ⟨u, rfl, C.property ((P.order ..).mp lt) hv⟩⟩

theorem ChainPresentation.push_pull {S : Chain M} (P : ChainPresentation S) (C : S.Cut) :
    P.push (P.pull C) = C := by
  apply Subtype.ext
  funext x
  apply propext
  constructor
  · rintro ⟨u, rfl, h⟩
    exact h
  · intro h
    obtain ⟨u, rfl⟩ := P.onto x
    exact ⟨u, rfl, h⟩

theorem ChainPresentation.injective {S : Chain M} (P : ChainPresentation S) {u v : Node}
    (e : P.point u = P.point v) : u = v := by
  rcases treeLt_total u v with eq | h | h
  · exact eq
  · exact (M.irrefl _ (e ▸ (P.order ..).mpr h)).elim
  · exact (M.irrefl _ (e ▸ (P.order ..).mpr h)).elim

theorem ChainPresentation.pull_push {S : Chain M} (P : ChainPresentation S) (C : CutOrbits.TreeCut) :
    P.pull (P.push C) = C := by
  apply Subtype.ext
  funext x
  apply propext
  constructor
  · rintro ⟨u, eq, hu⟩
    exact P.injective eq ▸ hu
  · exact fun h => ⟨x, rfl, h⟩

private theorem present_chain (S : Chain M) (E : LinearExtension M)
    (embed : M.Domain → Node) (injective : ∀ {a b}, embed a = embed b → a = b)
    (compare : ∀ a b, E.lt a b ↔ treeLt (embed a) (embed b))
    (present : Nonempty S.Point)
    (below : ∀ a : S.Point, ∃ b : S.Point, M.lt b.val a.val)
    (above : ∀ a : S.Point, ∃ b : S.Point, M.lt a.val b.val)
    (between : ∀ a b : S.Point, M.lt a.val b.val → ∃ c : S.Point, M.lt a.val c.val ∧ M.lt c.val b.val) :
    Nonempty (ChainPresentation S) := by
  classical
  have reflects (a b : S.Point) : M.lt a.val b.val ↔ treeLt (embed a.val) (embed b.val) := by
    refine ⟨fun lt => (compare _ _).mp (E.extendsOrder lt), fun lt => ?_⟩
    rcases S.total a.property b.property with eq | h | h
    · exact (treeLt_irrefl _ (eq ▸ lt)).elim
    · exact h
    · exact (treeLt_irrefl _ (treeLt_trans lt ((compare _ _).mp (E.extendsOrder h)))).elim
  let marked (u : Node) := ∃ a : S.Point, embed a.val = u
  have dense : DenseMarked marked := by
    obtain ⟨a⟩ := present
    refine ⟨⟨embed a.val, a, rfl⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, h⟩ := below x
      exact ⟨embed y.val, ⟨y, rfl⟩, (reflects _ _).mp h⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, h⟩ := above x
      exact ⟨embed y.val, ⟨y, rfl⟩, (reflects _ _).mp h⟩
    · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ h
      obtain ⟨c, left, right⟩ := between a b ((reflects _ _).mpr h)
      exact ⟨embed c.val, ⟨c, rfl⟩, (reflects _ _).mp left, (reflects _ _).mp right⟩
  obtain ⟨f, inside, onto, cmp⟩ := exists_markedDenseIso dense
  let point (u : Node) := Classical.choose (inside u)
  have repr (u : Node) : embed (point u).val = f u := Classical.choose_spec (inside u)
  refine ⟨⟨point, ?_, ?_⟩⟩
  · intro a
    obtain ⟨u, eq⟩ := onto (embed a.val) ⟨a, rfl⟩
    exact ⟨u, Subtype.ext (injective ((repr u).trans eq))⟩
  · intro u v
    rw [reflects, repr, repr, cmp]

inductive NamedAxis (S : Chain M) (c : Nat) where
  | empty (absent : ∀ _a : S.Point, False)
  | singleton (point : S.Point) (unique : ∀ a : S.Point, a = point)
  | dense (presentation : ChainPresentation S) (names : Fin c → CutOrbits.TreeCut)
      (sorted : CutOrbits.StrictSorted names) (paired : CutSlots.Paired names)

def NamedAxis.shape {S : Chain M} : NamedAxis S c → ProtectedChainPlan.Shape
  | .empty _ => .empty
  | .singleton .. => .singleton
  | .dense .. => .dense

noncomputable def NamedAxis.kind {S : Chain M} (A : NamedAxis S c) (j : Fin c) : CutOrbits.CutKind :=
  match A with
  | .empty _ => .empty
  | .singleton .. => if j.val = 1 then .full else .empty
  | .dense _ names _ _ => CutOrbits.cutKindOf (names j)

def NamedAxis.cut {S : Chain M} (A : NamedAxis S c) (j : Fin c) : S.Cut :=
  match A with
  | .empty _ => ⟨fun _ => False, fun {_ _} _ h => h⟩
  | .singleton .. =>
    if j.val = 1 then ⟨fun _ => True, fun {_ _} _ _ => trivial⟩
    else ⟨fun _ => False, fun {_ _} _ h => h⟩
  | .dense P names _ _ => P.push (names j)

private theorem exists_named_axis {hM : Models J M} {E : LinearExtension M}
    (D : ModelBranchData hM E) (regular : DenseProtectedChains J M)
    (embed : M.Domain → Node) (injective : ∀ {a b}, embed a = embed b → a = b)
    (compare : ∀ a b, E.lt a b ↔ treeLt (embed a) (embed b)) (i : Fin J.colors) :
    ∃ A : NamedAxis (LinearExtension.protectedChain hM i) (NameCount J.colors),
      ((chainSpecified J i ∨ A.shape = .empty) ∧
        (Clause.b1 i ∈ J.clauses → A.shape ≠ .dense)) ∧
      ∀ C ∈ D.requiredCuts i, ∃ j, A.cut j = C := by
  classical
  let S := LinearExtension.protectedChain hM i
  have both : 1 < NameCount J.colors := by unfold NameCount nameLimit; omega
  by_cases existsPoint : Nonempty S.Point
  · obtain ⟨p⟩ := existsPoint
    have specified :=  p.property.1
    by_cases unique : ∀ a : S.Point, a = p
    · refine ⟨.singleton p unique, ⟨Or.inl specified, fun _ h => by cases h⟩, ?_⟩
      intro C _
      by_cases inCut : C.val p
      · refine ⟨⟨1, both⟩, Subtype.ext (funext fun a => ?_)⟩
        rw [unique a]
        exact propext ⟨fun _ => inCut, fun _ => trivial⟩
      · refine ⟨⟨0, by omega⟩, Subtype.ext (funext fun a => ?_)⟩
        rw [unique a]
        exact propext ⟨False.elim, inCut⟩
    · have nb1 : Clause.b1 i ∉ J.clauses := by
        intro b1
        exact unique (fun a => Subtype.ext (hM _ b1 a.val p.val a.property.2 p.property.2))
      rcases regular i specified with atMostOne | ⟨below, above, between⟩
      · exact (unique (fun a => Subtype.ext (atMostOne a.val p.val a.property.2 p.property.2))).elim
      · obtain ⟨P⟩ := present_chain S E embed injective compare ⟨p⟩
          (fun a => let ⟨b, hb, lt⟩ := below a.val a.property.2; ⟨⟨b, specified, hb⟩, lt⟩)
          (fun a => let ⟨b, hb, lt⟩ := above a.val a.property.2; ⟨⟨b, specified, hb⟩, lt⟩)
          (fun a b lt => let ⟨c, hc, l, r⟩ := between a.val b.val a.property.2 b.property.2 lt
            ⟨⟨c, specified, hc⟩, l, r⟩)
        obtain ⟨names, sorted, paired, located⟩ := D.exists_dense_axis_names i P.pull
        refine ⟨.dense P names sorted paired, ⟨Or.inl specified, fun h => (nb1 h).elim⟩, ?_⟩
        intro C hc
        obtain ⟨j, eq⟩ := located C hc
        exact ⟨j, (congrArg P.push eq).trans (P.push_pull C)⟩
  · refine ⟨.empty (fun a => existsPoint ⟨a⟩),
      ⟨Or.inr rfl, fun _ h => by cases h⟩, fun _ _ => ?_⟩
    exact ⟨⟨0, by omega⟩, Subtype.ext (funext (fun a => (existsPoint ⟨a⟩).elim))⟩

/-- Indices for the actual model bounds in a table of names of the size
used by the finite branch generator. -/
structure NamedModelBranch {hM : Models J M} {E : LinearExtension M} (D : ModelBranchData hM E) where
  axes : (i : Fin J.colors) → NamedAxis (LinearExtension.protectedChain hM i) (NameCount J.colors)
  allowedShape : ∀ i, ProtectedChainPlan.validShape J i (axes i).shape = true
  cutNames : ∀ i C, C ∈ D.requiredCuts i → ∃ j, (axes i).cut j = C
  prec : Fin (NameCount J.colors) → DataValue
  precSorted : ∀ i j, i.val < j.val → order.lt (prec i) (prec j)
  precNames : ∀ x, x ∈ D.requiredPrecedence → ∃ j, prec j = x

namespace NamedModelBranch

variable {hM : Models J M} {E : LinearExtension M} {D : ModelBranchData hM E} (N : NamedModelBranch D)

noncomputable def cutName (i : Fin J.colors) (C : (LinearExtension.protectedChain hM i).Cut)
    (covered : C ∈ D.requiredCuts i) : Fin (NameCount J.colors) :=
  Classical.choose (N.cutNames i C covered)

theorem cutName_spec (i : Fin J.colors) (C : (LinearExtension.protectedChain hM i).Cut)
    (covered : C ∈ D.requiredCuts i) : (N.axes i).cut (N.cutName i C covered) = C :=
  Classical.choose_spec (N.cutNames i C covered)

noncomputable def precName (x : DataValue) (covered : x ∈ D.requiredPrecedence) : Fin (NameCount J.colors) :=
  Classical.choose (N.precNames x covered)

theorem precName_spec (x : DataValue) (covered : x ∈ D.requiredPrecedence) :
    N.prec (N.precName x covered) = x :=
  Classical.choose_spec (N.precNames x covered)

private noncomputable def boundRecord {upper : Bool} {t : Class J.colors}
    {b : ClassExtrema hM D.precedence t upper} (h : D.extrema t upper = some b) :
    Bounds J.colors (NameCount J.colors) :=
  ⟨⟨N.precName b.precedence.bound (D.requiredPrecedence_class h), b.precedence.attained⟩,
    fun i => ⟨N.cutName i (b.lo i).bound (D.requiredCuts_class h i).1, (b.lo i).attained⟩,
    fun i => ⟨N.cutName i (b.hi i).bound (D.requiredCuts_class h i).2, (b.hi i).attained⟩⟩

noncomputable def bounds (upper : Bool) (t : Class J.colors) : Option (Bounds J.colors (NameCount J.colors)) :=
  match h : D.extrema t upper with
  | none => none
  | some _ => some (N.boundRecord h)

theorem bounds_occupied (upper : Bool) (t : Class J.colors) :
    (N.bounds upper t).isSome = true ↔ ∃ a, InClass J M t a := by
  rw [← D.occupied t upper]
  unfold bounds
  split
  · rename_i h
    rw [show (D.extrema t upper).isSome = false from congrArg Option.isSome h]
    rfl
  · rename_i b h
    rw [show (D.extrema t upper).isSome = true from congrArg Option.isSome h]
    rfl

theorem bound_describes (upper : Bool) (t : Class J.colors)
    (b : Bounds J.colors (NameCount J.colors)) (hb : N.bounds upper t = some b) :
    ∃ stats : ClassExtrema hM D.precedence t upper,
      D.extrema t upper = some stats ∧ N.prec b.precedence.bound = stats.precedence.bound ∧
      b.precedence.attained = stats.precedence.attained ∧
      ∀ i, (N.axes i).cut (b.lo i).bound = (stats.lo i).bound ∧
        (b.lo i).attained = (stats.lo i).attained ∧
        (N.axes i).cut (b.hi i).bound = (stats.hi i).bound ∧
        (b.hi i).attained = (stats.hi i).attained := by
  unfold bounds at hb
  split at hb
  · cases hb
  · rename_i stats he
    have e := Option.some.inj hb
    subst b
    exact ⟨stats, he, N.precName_spec _ (D.requiredPrecedence_class he), rfl, fun i =>
      ⟨N.cutName_spec _ _ (D.requiredCuts_class he i).1, rfl,
        N.cutName_spec _ _ (D.requiredCuts_class he i).2, rfl⟩⟩

noncomputable def rectangle (p r : Fin J.colors) : ProtectedRectangles.Rectangle
    J.colors J.colors (NameCount J.colors) := by
  classical
  exact match h : D.rectangles p r with
  | .inactive _ | .emptyLeft _ => .empty true
  | .emptyRight _ => .empty false
  | .separated b => .separated (N.precName b.precedence (D.requiredPrecedence_rectangle h)) b.strictLeft {
      above := fun t => decide (b.cuts.sepAbove t)
      below := fun t => decide (b.cuts.sepBelow t)
      lo := fun i => N.cutName i _ (D.requiredCuts_rectangle h i).1
      hi := fun i => N.cutName i _ (D.requiredCuts_rectangle h i).2.1
      atLeft := fun i => N.cutName i _ (D.requiredCuts_rectangle h i).2.2.1
      atRight := fun i => N.cutName i _ (D.requiredCuts_rectangle h i).2.2.2
    }

noncomputable def branch : Branch J.colors :=
  ⟨classLimit J.colors, NameCount J.colors, fun i => (N.axes i).shape, fun i => (N.axes i).kind,
    classLabel M, N.bounds, N.rectangle⟩

theorem branch_mem : N.branch ∈ enumerate J.colors :=
  mem_enumerate _ (Nat.le_refl _) (Nat.le_refl _)

end NamedModelBranch

theorem exists_named_model_branch {hM : Models J M} {E : LinearExtension M}
    (D : ModelBranchData hM E) (regular : DenseProtectedChains J M) (enum : Enumeration M.Domain) :
    Nonempty (NamedModelBranch D) := by
  classical
  obtain ⟨embed, inj, cmp⟩ := exists_treeEmbedding enum E.lt E.irrefl E.trans E.total
  have ax (i : Fin J.colors) := exists_named_axis D regular embed inj cmp i
  obtain ⟨prec, sorted, located⟩ := D.exists_precedence_names
  exact ⟨⟨fun i => Classical.choose (ax i), fun i =>
    (ProtectedChainPlan.validShape_iff ..).mpr (Classical.choose_spec (ax i)).1,
    fun i => (Classical.choose_spec (ax i)).2, prec, sorted, located⟩⟩

/-- The named data extracted from a satisfying model produces a member of
the finite branch enumeration. -/
theorem satisfiable_has_named_branch (J : Decision.ProtectedInput) (sat : Decision.ProtectedSat J) :
    ∃ (M : ColoredOrder J.val.colors) (hM : Models J.val M) (E : LinearExtension M)
      (D : ModelBranchData hM E) (N : NamedModelBranch D),
      DenseProtectedChains J.val M ∧ Nonempty (Enumeration M.Domain) ∧ N.branch ∈ enumerate J.val.colors := by
  obtain ⟨M, hM, ⟨enum⟩, regular, _⟩ :=
    (protected_sat_iff_enumerated_certificate J.val J.property).mp sat
  obtain ⟨E⟩ := exists_linearExtension M
  obtain ⟨D⟩ := exists_model_branch_data hM E enum
  obtain ⟨N⟩ := exists_named_model_branch D regular enum
  exact ⟨M, hM, E, D, N, regular, ⟨enum⟩, N.branch_mem⟩

/-- Map the countable cut-code order into a bounded interval of the
conditionally complete data order. -/
def cutData (x : Node) : DataValue := principal ([false, true] ++ x)

theorem cutData_lt_iff {a b : Node} : order.lt (cutData a) (cutData b) ↔ treeLt a b := by
  rw [cutData, cutData, principal_lt_iff]
  rfl

private theorem cutData_bounded (x : Node) :
    order.lt (principal [false]) (cutData x) ∧ order.lt (cutData x) (principal []) :=
  ⟨principal_lt_iff.mpr (treeLt_right_subtree [false] x),
    principal_lt_iff.mpr (treeLt_left_subtree [] (true :: x))⟩

structure ModelTree {hM : Models J M} {E : LinearExtension M} {D : ModelBranchData hM E}
    (N : NamedModelBranch D) where
  node : M.Domain → Node
  injective : ∀ {a b}, node a = node b → a = b
  inorder : ∀ a b, E.lt a b ↔ treeLt (node a) (node b)
  codes : CutEncoding.ProfileCodes hM
  states : Node → Fin N.branch.States
  data : Node → Fin N.branch.Registers → DataValue
  bounded : ∃ lo hi, order.le lo hi ∧ ∀ u j, order.le lo (data u j) ∧ order.le (data u j) hi
  marks : ∀ i u, (N.branch.axes i).labels.chain (states u) = true ↔
    ∃ p : (LinearExtension.protectedChain hM i).Point, node p.val = u
  tag_at : ∀ a, chainSpecified J (M.color a) →
    N.branch.layout.tag (states (node a)) = some (classOf M a)
  named_membership : ∀ i (a : (LinearExtension.protectedChain hM i).Point) j,
    (N.branch.axes i).labels.member j (states (node a.val)) = true ↔ ((N.axes i).cut j).val a
  names : ∀ u j, data u (N.branch.layout.name j) = N.prec j
  prec_at : ∀ a, data (node a) N.branch.layout.precedence = D.precedence a
  rank_at : ∀ i (a : (LinearExtension.protectedChain hM i).Point),
    data (node a.val) (N.branch.axes i).rank = cutData ((codes i).rank a)
  boundary_at : ∀ a, chainSpecified J (M.color a) → ∀ i hi,
    data (node a) (N.branch.layout.boundary i hi) = cutData (((codes i).code (a, hi)).boundary)
  closed_at : ∀ a, chainSpecified J (M.color a) → ∀ i hi,
    N.branch.layout.closed i hi (states (node a)) = ((codes i).code (a, hi)).closed

private theorem finite_bounds (xs : List DataValue) :
    ∃ lo hi, order.le lo (principal [false]) ∧ order.le (principal []) hi ∧
      ∀ x ∈ xs, order.le lo x ∧ order.le x hi := by
  induction xs with
  | nil => exact ⟨principal [false], principal [], Or.inl rfl, Or.inl rfl, by simp⟩
  | cons h t ih =>
    obtain ⟨lo, hi, lower, upper, bounds⟩ := ih
    let low := order.low lo h
    let high := order.high hi h
    have trans {a b c : DataValue} (h : order.le a b) (e : order.le b c) : order.le a c :=
      h.elim (fun h => h ▸ e) (fun h => Or.inr (order.lt_of_lt_le h e))
    refine ⟨low, high, trans (order.low_le_left ..) lower, trans upper (order.left_le_high ..), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hh
    · exact ⟨order.low_le_right .., order.right_le_high ..⟩
    · exact ⟨trans (order.low_le_left ..) (bounds x hh).1, trans (bounds x hh).2 (order.left_le_high ..)⟩

set_option maxHeartbeats 600000 in
theorem exists_model_tree {hM : Models J M} {E : LinearExtension M} {D : ModelBranchData hM E}
    (N : NamedModelBranch D) (enum : Enumeration M.Domain) : Nonempty (ModelTree N) := by
  classical
  let B := N.branch
  obtain ⟨node, inj, cmp⟩ := exists_treeEmbedding enum E.lt E.irrefl E.trans E.total
  obtain ⟨codes⟩ := CutEncoding.exists_profileCodes hM enum
  let Prot := {a : M.Domain // chainSpecified J (M.color a)}
  let chosen (u : Node) : Option Prot :=
    if h : ∃ a : Prot, node a.val = u then some (Classical.choose h) else none
  have chosenAt (a : Prot) : chosen (node a.val) = some a := by
    have h : ∃ b : Prot, node b.val = node a.val := ⟨a, rfl⟩
    simp only [chosen, dite_eq_left h, Option.some.injEq]
    exact Subtype.ext (inj (Classical.choose_spec h))
  have chosenSound {u : Node} {a : Prot} (h : chosen u = some a) : node a.val = u := by
    unfold chosen at h
    split at h
    · have he := Option.some.inj h
      exact he ▸ Classical.choose_spec (by assumption : ∃ a : Prot, node a.val = u)
    · cases h
  let tag (u : Node) := (chosen u).map (fun a => classOf M a.val)
  let closed (u : Node) (i : Fin J.colors) (hi : Bool) :=
    ((chosen u).map fun a => ((codes i).code (a.val, hi)).closed).getD false
  let member (u : Node) (j : Fin B.names) :=
    ((chosen u).map fun a =>
      decide (((N.axes (M.color a.val)).cut j).val ⟨a.val, a.property, rfl⟩)).getD false
  let candidates (u : Node) := B.existsState (tag u) (closed u) (member u)
  let q (u : Node) := Classical.choose (candidates u)
  have stateAt (u : Node) := Classical.choose_spec (candidates u)
  let original (u : Node) :=
    if h : ∃ a, node a = u then D.precedence (Classical.choose h) else principal []
  let rank (u : Node) (i : Fin J.colors) := match chosen u with
    | none => principal []
    | some a =>
      if h : M.color a.val = i then cutData ((codes i).rank ⟨a.val, h ▸ a.property, h⟩)
      else principal []
  let boundary (u : Node) (i : Fin J.colors) (hi : Bool) :=
    ((chosen u).map fun a => cutData (((codes i).code (a.val, hi)).boundary)).getD (principal [])
  let V (u : Node) := B.valuation (original u) N.prec (rank u) (boundary u)
  refine ⟨⟨node, inj, cmp, codes, q, V, ?_, ?_, ?_, ?_, fun u j => B.valuation_name .., ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨lo, hi, lower, upper, cover⟩ := finite_bounds (List.ofFn N.prec)
    have trans {a b c : DataValue} (h : order.le a b) (e : order.le b c) : order.le a c :=
      h.elim (fun h => h ▸ e) (fun h => Or.inr (order.lt_of_lt_le h e))
    have interval : order.le (principal [false]) (principal []) :=
      Or.inr (principal_lt_iff.mpr (treeLt_append_false []))
    have fallback : order.le lo (principal []) ∧ order.le (principal []) hi :=
      ⟨trans lower interval, upper⟩
    have code (x : Node) : order.le lo (cutData x) ∧ order.le (cutData x) hi :=
      ⟨trans lower (Or.inr (cutData_bounded x).1), trans (Or.inr (cutData_bounded x).2) upper⟩
    refine ⟨lo, hi, trans fallback.1 upper, fun u j => B.valuation_values
      (fun x => order.le lo x ∧ order.le x hi) (original u) N.prec (rank u) (boundary u) ?_
      (fun i => cover _ (List.mem_ofFn.mpr ⟨i, rfl⟩)) ?_ ?_ j⟩
    · unfold original
      split
      · rename_i h
        have b := D.bounded (Classical.choose h)
        exact ⟨trans lower (Or.inr b.1), trans (Or.inr b.2) upper⟩
      · exact fallback
    · intro i
      cases h : chosen u with
      | none => simpa only [rank, h] using fallback
      | some a =>
        by_cases axis : M.color a.val = i
        · simpa only [rank, h, dite_eq_left axis] using code ((codes i).rank ⟨a.val, axis ▸ a.property, axis⟩)
        · simpa only [rank, h, dite_eq_right axis] using fallback
    · intro i hi
      unfold boundary
      cases chosen u
      · exact fallback
      · exact code _
  · intro i u
    change ((B.layout.tag (q u)).any (fun t => (classLabel M t).axis == i)) = true ↔ _
    rw [(stateAt u).1]
    unfold tag
    cases h : chosen u with
    | none =>
      constructor
      · intro hn
        cases hn
      · rintro ⟨a, eq⟩
        have existsA : ∃ a : Prot, node a.val = u := ⟨⟨a.val, a.property.2.symm ▸ a.property.1⟩, eq⟩
        simp [chosen, existsA] at h
    | some a =>
      have au := chosenSound h
      change ((classLabel M (classOf M a.val)).axis == i) = true ↔ _
      rw [classLabel_axis, classOf_axis, beq_iff_eq]
      refine ⟨fun eq => ⟨⟨a.val, eq ▸ a.property, eq⟩, au⟩, fun ⟨x, eq⟩ => ?_⟩
      exact (inj (au.trans eq.symm)) ▸ x.property.2
  · intro a ha
    rw [(stateAt (node a)).1]
    simp only [tag, chosenAt ⟨a, ha⟩, Option.map_some]
    rfl
  · intro i a j
    rw [(stateAt (node a.val)).2.2 i j]
    let p : Prot := ⟨a.val, a.property.2.symm ▸ a.property.1⟩
    have h : chosen (node a.val) = some p := chosenAt p
    simp only [member, h, Option.map_some, Option.getD_some, decide_eq_true_eq]
    have same (i' : Fin J.colors) (e : M.color a.val = i') (specified : chainSpecified J (M.color a.val)) :
        ((N.axes (M.color a.val)).cut j).val ⟨a.val, specified, rfl⟩ ↔
          ((N.axes i').cut j).val ⟨a.val, e ▸ specified, e⟩ := by
      subst i'
      rfl
    exact same i a.property.2 p.property
  · intro a
    rw [show V (node a) B.layout.precedence = original (node a) from B.valuation_precedence ..]
    have h : ∃ b, node b = node a := ⟨a, rfl⟩
    simp only [original, dite_eq_left h, inj (Classical.choose_spec h)]
  · intro i a
    rw [show V (node a.val) (B.axes i).rank = rank (node a.val) i from B.valuation_rank ..]
    let p : Prot := ⟨a.val, a.property.2.symm ▸ a.property.1⟩
    have h : chosen (node a.val) = some p := chosenAt p
    simp only [rank, h]
    exact dite_eq_left a.property.2
  · intro a ha i hi
    rw [show V (node a) (B.layout.boundary i hi) = boundary (node a) i hi from B.valuation_boundary ..]
    simp [boundary, chosenAt ⟨a, ha⟩]
  · intro a ha i hi
    rw [(stateAt (node a)).2.1]
    simp [closed, chosenAt ⟨a, ha⟩]

/-- The class occupancy and precedence queries have exact annotations
over the base tree extracted from the model. -/
theorem ModelTree.exists_target_annotations {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N) :
    let B := N.branch
    let req := ProtectedTargetPlan.requests B.layout B.table B.axes
    ∃ (q : Node → ProtectedTargetPlan.State B.States B.classes)
      (V : ProtectedTargetPlan.Values B.Registers B.classes),
      baseStates q = T.states ∧
      (∀ u i v j, T.data u i = T.data v j ↔ baseValues V u i = baseValues V v j) ∧
      (∀ u i v j, order.lt (T.data u i) (T.data v j) ↔ treeLt (baseValues V u i) (baseValues V v j)) ∧
      TreeExtrema.Exact (layout (table req)) V ∧
      (∀ i, LocalRun (table req i) q V ∧ Breaks (table req i) q) ∧
      ∃ atValue : Node → DataValue,
        (∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y)) ∧
        ∀ u i, atValue (baseValues V u i) = T.data u i := by
  obtain ⟨lo, hi, bounds⟩ := T.bounded
  exact TreeQueryRealization.realize_ordered_requests _
    (fun i => ProtectedTargetPlan.requests_readEarlier N.branch.layout N.branch.table N.branch.axes i)
    T.states T.data lo hi bounds

theorem ModelTree.class_mask_iff {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (t : Class J.colors) (u : Node) :
    ProtectedTargetPlan.mask N.branch.layout N.branch.table N.branch.axes t (T.states u) = true ↔
    ∃ a, InClass J M t a ∧ T.node a = u := by
  change (N.branch.layout.tag (T.states u) == some t &&
    (N.branch.axes (classLabel M t).axis).labels.chain (T.states u)) = true ↔ _
  simp only [classLabel_axis, Bool.and_eq_true, T.marks]
  constructor
  · rintro ⟨tagged, a, rfl⟩
    have specified : chainSpecified J (M.color a.val) := a.property.2.symm ▸ a.property.1
    exact ⟨a.val, ⟨specified, Option.some.inj
      ((T.tag_at a.val specified).symm.trans (beq_iff_eq.mp tagged))⟩, rfl⟩
  · rintro ⟨a, ⟨specified, tag⟩, rfl⟩
    have color : M.color a = classAxis t := (classOf_axis M a).symm.trans (congrArg classAxis tag)
    rw [T.tag_at a specified, tag]
    exact ⟨beq_iff_eq.mpr rfl, ⟨⟨a, color ▸ specified, color⟩, rfl⟩⟩

private theorem register_bound_transport {q : Node → Prop} {V : Node → Node}
    (atValue : Node → DataValue)
    (atOrder : ∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y))
    (upper : Bool) (s : Summary Node)
    (bound : ExactBound (orientedOrder (!upper) order) (image q (fun u => atValue (V u)))
      (s.map atValue)) :
    ExactBound (MixedProtectedBounds.direction upper treeAxisOrder) (image q V) s := by
  have inj {x y} (eq : atValue x = atValue y) : x = y := by
    rcases treeLt_total x y with rfl | lt | lt
    · rfl
    · exact (order.irrefl _ (eq ▸ (atOrder x y).mp lt)).elim
    · exact (order.irrefl _ (eq ▸ (atOrder y x).mp lt)).elim
  have weak (x y : Node) :
      (MixedProtectedBounds.direction upper treeAxisOrder).le x y ↔
        (orientedOrder (!upper) order).le (atValue x) (atValue y) := by
    cases upper
    · exact or_congr ⟨congrArg atValue, inj⟩ (atOrder y x)
    · exact or_congr ⟨congrArg atValue, inj⟩ (atOrder x y)
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨u, hu, rfl⟩
    exact (weak _ _).mpr (bound.bounds _ ⟨u, hu, rfl⟩)
  · intro y hy
    apply (weak _ _).mpr
    apply bound.least
    rintro x ⟨u, hu, rfl⟩
    exact (weak _ _).mp (hy _ ⟨u, hu, rfl⟩)
  · refine bound.attained.trans ?_
    exact ⟨fun ⟨u, hu, eq⟩ => ⟨u, hu, inj eq⟩, fun ⟨u, hu, eq⟩ => ⟨u, hu, congrArg atValue eq⟩⟩

set_option maxHeartbeats 700000 in
theorem ModelTree.verify_target_plan {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (regular : DenseProtectedChains J M)
    (q : Node → ProtectedTargetPlan.State N.branch.States N.branch.classes)
    (V : ProtectedTargetPlan.Values N.branch.Registers N.branch.classes)
    (base : baseStates q = T.states)
    (exactV : TreeExtrema.Exact (layout (ProtectedTargetPlan.queries N.branch.layout N.branch.table N.branch.axes)) V)
    (queriesOk : ∀ i, LocalRun (ProtectedTargetPlan.queries N.branch.layout N.branch.table N.branch.axes i) q V ∧
      Breaks (ProtectedTargetPlan.queries N.branch.layout N.branch.table N.branch.axes i) q)
    (atValue : Node → DataValue)
    (atOrder : ∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y))
    (restored : ∀ u i, atValue (baseValues V u i) = T.data u i) :
    ProtectedTargetPlan.Verified N.branch.layout N.branch.table N.branch.axes q V := by
  let B := N.branch
  have eq (u : Node) (i : Fin B.Registers) (v : Node) (j : Fin B.Registers) :
      T.data u i = T.data v j ↔ baseValues V u i = baseValues V v j := by
    rw [← restored u i, ← restored v j]
    refine ⟨fun eq => ?_, congrArg atValue⟩
    rcases treeLt_total (baseValues V u i) (baseValues V v j) with h | h | h
    · exact h
    · exact (order.irrefl _ (eq ▸ (atOrder _ _).mp h)).elim
    · exact (order.irrefl _ (eq ▸ (atOrder _ _).mp h)).elim
  have lt (u : Node) (i : Fin B.Registers) (v : Node) (j : Fin B.Registers) :
      order.lt (T.data u i) (T.data v j) ↔ treeLt (baseValues V u i) (baseValues V v j) := by
    rw [← restored u i, ← restored v j, ← atOrder]
  have localProfiles : ProtectedTargetPlan.LocalProfileChecks B.layout B.axes (baseStates q) (baseValues V) := by
    refine ⟨?_, ?_⟩
    · intro i p hi
      obtain ⟨u, hm⟩ := p
      rw [base] at hm
      obtain ⟨a, e⟩ := (T.marks i u).mp hm
      have specified := a.property.2.symm ▸ a.property.1
      have anchor : (T.codes i).code (a.val, hi) = ⟨(T.codes i).rank a, hi⟩ := by
        cases hi
        · exact T.codes.lo_at_anchor regular a
        · exact T.codes.hi_at_anchor a
      rw [ProtectedTargetPlan.code, CutEncoding.Code.mk.injEq]
      constructor
      · apply (eq ..).mp
        change T.data u (B.layout.boundary i hi) = T.data u (B.axes i).rank
        rw [← e, T.rank_at, T.boundary_at a.val specified, anchor]
      · change B.layout.closed i hi (baseStates q u) = hi
        rw [base, ← e, T.closed_at a.val specified, anchor]
    · intro i p j
      obtain ⟨u, hm⟩ := p
      rw [base] at hm
      obtain ⟨a, e⟩ := (T.marks i u).mp hm
      have specified := a.property.2.symm ▸ a.property.1
      have bound := ((T.codes j).included (a.val, false) (a.val, true)).mp
        ((LinearExtension.protectedChain hM j).lo_le_hi a.val)
      change CutEncoding.Code.LE
        ⟨baseValues V u (B.layout.boundary j false), B.layout.closed j false (baseStates q u)⟩
        ⟨baseValues V u (B.layout.boundary j true), B.layout.closed j true (baseStates q u)⟩
      rw [base, ← e, T.closed_at a.val specified, T.closed_at a.val specified]
      rcases bound with strict | ⟨same, flags⟩
      · apply Or.inl
        apply (lt ..).mp
        rw [T.boundary_at a.val specified, T.boundary_at a.val specified, cutData_lt_iff]
        exact strict
      · refine Or.inr ⟨(eq ..).mp ?_, flags⟩
        rw [T.boundary_at a.val specified, T.boundary_at a.val specified, same]
  refine ProtectedTargetPlan.verified_of_semantics ?_ localProfiles exactV queriesOk ?_ ?_ ?_
  · intro u
    rw [base]
    apply (ProtectedTargetPlan.tagsAgree_iff ..).mpr
    intro i hi
    obtain ⟨a, e⟩ := (T.marks i u).mp hi
    have specified := a.property.2.symm ▸ a.property.1
    exact ⟨classOf M a.val, e ▸ T.tag_at a.val specified,
      (classLabel_axis M _).trans ((classOf_axis M a.val).trans a.property.2)⟩
  · intro i j lij
    apply (lt ..).mp
    rw [T.names, T.names]
    exact N.precSorted i j lij
  · intro upper t
    change (N.bounds upper t).isSome = true ↔ _
    refine (N.bounds_occupied upper t).trans ?_
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨T.node a, by rw [base]; exact (T.class_mask_iff t _).mpr ⟨a, ha, rfl⟩⟩
    · rintro ⟨u, hu⟩
      rw [base] at hu
      obtain ⟨a, ha, _⟩ := (T.class_mask_iff t u).mp hu
      exact ⟨a, ha⟩
  · intro upper t b hb
    change N.bounds upper t = some b at hb
    obtain ⟨stats, _, nameBound, hit, _⟩ := N.bound_describes upper t b hb
    apply register_bound_transport atValue atOrder
    have images : image (fun u => ProtectedTargetPlan.mask B.layout B.table B.axes t (baseStates q u) = true)
        (fun u => atValue (baseValues V u B.layout.precedence)) =
        image (InClass J M t) D.precedence := by
      funext x
      apply propext
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [base] at hu
        obtain ⟨a, ha, rfl⟩ := (T.class_mask_iff t u).mp hu
        exact ⟨a, ha, (T.prec_at a).symm.trans (restored _ _).symm⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨T.node a, by rw [base]; exact (T.class_mask_iff t _).mpr ⟨a, ha, rfl⟩,
          (restored _ _).trans (T.prec_at a)⟩
    rw [images]
    have e : atValue (ProtectedTargetPlan.named N.branch.layout V b.precedence.bound) = stats.precedence.bound :=
      (restored _ _).trans ((T.names _ _).trans nameBound)
    simp only [Summary.map, e, hit]
    exact stats.exactPrec

theorem ModelTree.exists_verified_target_plan {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (regular : DenseProtectedChains J M) :
    let B := N.branch
    ∃ (q : Node → ProtectedTargetPlan.State B.States B.classes)
      (V : ProtectedTargetPlan.Values B.Registers B.classes),
      baseStates q = T.states ∧ ProtectedTargetPlan.Verified B.layout B.table B.axes q V := by
  obtain ⟨q, V, base, _, _, exactV, queriesOk, atValue, atOrder, restored⟩ := T.exists_target_annotations
  exact ⟨q, V, base, T.verify_target_plan regular q V base exactV queriesOk atValue atOrder restored⟩

theorem ModelTree.chain_order {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    {i : Fin J.colors} (a b : (LinearExtension.protectedChain hM i).Point) :
    M.lt a.val b.val ↔ treeLt (T.node a.val) (T.node b.val) := by
  refine ⟨fun lt => (T.inorder ..).mp (E.extendsOrder lt), fun lt => ?_⟩
  rcases (LinearExtension.protectedChain hM i).total a.property b.property with e | h | h
  · exact (treeLt_irrefl _ (e ▸ lt)).elim
  · exact h
  · exact (treeLt_irrefl _ (treeLt_trans lt ((T.inorder ..).mp (E.extendsOrder h)))).elim

set_option maxHeartbeats 600000 in
theorem ModelTree.axis_diagram {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N) (i : Fin J.colors) :
    (N.branch.axes i).Holds T.states := by
  let L := (N.branch.axes i).labels
  let S := LinearExtension.protectedChain hM i
  have marks (u : Node) : L.chain (T.states u) = true ↔ ∃ a : S.Point, T.node a.val = u := T.marks i u
  have member (a : S.Point) (j : Fin N.branch.names) :
      L.member j (T.states (T.node a.val)) = true ↔ ((N.axes i).cut j).val a := T.named_membership i a j
  change (match (N.axes i).shape with
    | .empty => FiniteCutAxis.Diagram L T.states false (N.axes i).kind
    | .singleton => FiniteCutAxis.Diagram L T.states true (N.axes i).kind
    | .dense => NamedCutPlan.Diagram L T.states (N.axes i).kind)
  generalize e : N.axes i = A at member ⊢
  cases A with
  | empty absent =>
    have missing (u : Node) : ¬ L.chain (T.states u) = true :=
      fun h => let ⟨a, _⟩ := (marks u).mp h; absent a
    refine ⟨⟨⟨(fun h => by cases h), ?_⟩, fun _ _ hu _ => (missing _ hu).elim⟩, fun _ => rfl,
      fun u hu _ => (missing u hu).elim⟩
    rintro ⟨u, hu⟩
    exact (missing u hu).elim
  | singleton point unique =>
    refine ⟨⟨⟨fun _ => ⟨T.node point.val, (marks _).mpr ⟨point, rfl⟩⟩, fun _ => rfl⟩, ?_⟩, ?_, ?_⟩
    · intro u v hu hv
      obtain ⟨a, rfl⟩ := (marks u).mp hu
      obtain ⟨b, rfl⟩ := (marks v).mp hv
      rw [unique a, unique b]
    · intro j
      change FiniteCutAxis.validKind true (if j.val = 1 then .full else .empty) = true
      split <;> decide
    · intro u hu j
      obtain ⟨a, rfl⟩ := (marks u).mp hu
      have h := member a j
      change L.member j (T.states (T.node a.val)) = (NamedAxis.kind (.singleton point unique) j == .full)
      dsimp [NamedAxis.cut, NamedAxis.kind] at h ⊢
      split at h
      · rename_i h1
        simpa [h1] using h.mpr True.intro
      · rename_i h1
        have hn : ¬ L.member j (T.states (T.node a.val)) = true := fun he => h.mp he
        simp only [h1]
        change L.member j (T.states (T.node a.val)) = false
        simpa only [Bool.not_eq_true] using hn
  | dense P names sorted paired =>
    let repr : NamedCutProjection.Presentation L T.states := {
      point := fun x => T.node (P.point x).val
      marked := fun x => (marks _).mpr ⟨P.point x, rfl⟩
      onto := by
        intro u hu
        obtain ⟨a, rfl⟩ := (marks u).mp hu
        obtain ⟨x, eq⟩ := P.onto a
        exact ⟨x, congrArg (fun a : S.Point => T.node a.val) eq⟩
      order := fun x y => (T.chain_order ..).symm.trans (P.order ..) }
    have init (j : Fin N.branch.names) : NamedCutPlan.Initial L T.states j := by
      intro u v um vm lt
      obtain ⟨a, rfl⟩ := (marks u).mp um
      obtain ⟨h, hb⟩ := Bool.and_eq_true_iff.mp vm
      obtain ⟨b, rfl⟩ := (marks v).mp h
      exact Bool.and_eq_true_iff.mpr ⟨um, (member a j).mpr
        ((P.push (names j)).property ((T.chain_order a b).mpr lt) ((member b j).mp hb))⟩
    have cuts : NamedCutProjection.cuts repr init = names := by
      funext j
      rw [← P.pull_push (names j)]
      apply Subtype.ext
      funext x
      apply propext
      change (L.chain (T.states (T.node (P.point x).val)) && L.member j (T.states (T.node (P.point x).val))) = true ↔ _
      rw [repr.marked x, Bool.true_and]
      exact member (P.point x) j
    change NamedCutPlan.Diagram L T.states (fun j => CutOrbits.cutKindOf (names j))
    apply (NamedCutProjection.diagram_iff repr init _).mpr
    rw [cuts]
    exact ⟨sorted, paired, fun _ => rfl⟩

private theorem exact_cut_bound_member (S : Chain M) {P : S.Cut → Prop} {upper : Bool}
    {b : Summary S.Cut} (exactB : ExactBound (orientedOrder (!upper) S.cutOrder) P b) (a : S.Point) :
    b.bound.val a ↔ (if upper then ∃ C, P C ∧ C.val a else ∀ C, P C → C.val a) := by
  cases upper
  · let I : S.Cut := ⟨fun x => ∀ C, P C → C.val x, fun {_ _} lt h C hc => C.property lt (h C hc)⟩
    have bound (C : S.Cut) (h : P C) : Included b.bound.val C.val := by
      rcases exactB.bounds C h with eq | lt
      · exact (cut_le_iff S).mp (Or.inl eq.symm)
      · exact (cut_le_iff S).mp (Or.inr lt)
    have below : (orientedOrder (!false) S.cutOrder).le b.bound I :=
      exactB.least I fun C h => by
        rcases (cut_le_iff S).mpr (show Included I.val C.val from fun {_} hi => hi C h) with eq | lt
        · exact Or.inl eq.symm
        · exact Or.inr lt
    have includes : Included I.val b.bound.val := by
      rcases below with eq | lt
      · exact (cut_le_iff S).mp (Or.inl eq.symm)
      · exact (cut_le_iff S).mp (Or.inr lt)
    exact ⟨fun h C hc => bound C hc h, fun h => includes h⟩
  · let U : S.Cut := ⟨fun x => ∃ C, P C ∧ C.val x, fun {_ _} lt ⟨C, h, hu⟩ => ⟨C, h, C.property lt hu⟩⟩
    have includes : Included b.bound.val U.val := (cut_le_iff S).mp
      (exactB.least U fun C hc => (cut_le_iff S).mpr (fun {_} h => ⟨C, hc, h⟩))
    exact ⟨fun h => includes h, fun ⟨C, hc, h⟩ => (cut_le_iff S).mp (exactB.bounds C hc) h⟩

noncomputable def modelCut {hM : Models J M} (i : Fin J.colors) (hi : Bool) (a : M.Domain) :
    (LinearExtension.protectedChain hM i).Cut :=
  let S := LinearExtension.protectedChain hM i
  if hi then ⟨S.hi a, S.hi_initial a⟩ else ⟨S.lo a, S.lo_initial a⟩

def ModelTree.liftCut {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (i : Fin J.colors) (C : (LinearExtension.protectedChain hM i).Cut) (u : Node) : Prop :=
  ∃ a, T.node a.val = u ∧ C.val a

theorem ModelTree.liftCut_at {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    {i : Fin J.colors} (C : (LinearExtension.protectedChain hM i).Cut)
    (a : (LinearExtension.protectedChain hM i).Point) : T.liftCut i C (T.node a.val) ↔ C.val a := by
  refine ⟨?_, fun h => ⟨a, rfl, h⟩⟩
  rintro ⟨b, e, h⟩
  exact (Subtype.ext (T.injective e) : b = a) ▸ h

theorem ModelTree.liftCut_injective {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    {i : Fin J.colors} {C F : (LinearExtension.protectedChain hM i).Cut}
    (e : T.liftCut i C = T.liftCut i F) : C = F := by
  apply Subtype.ext
  funext a
  apply propext
  rw [← T.liftCut_at C a, ← T.liftCut_at F a, e]

private theorem data_eq_iff (atValue : Node → DataValue)
    (atOrder : ∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y)) (x y : Node) :
    x = y ↔ atValue x = atValue y := by
  refine ⟨congrArg atValue, fun e => ?_⟩
  rcases treeLt_total x y with eq | lt | lt
  · exact eq
  · exact (order.irrefl _ (e ▸ (atOrder x y).mp lt)).elim
  · exact (order.irrefl _ (e ▸ (atOrder y x).mp lt)).elim

theorem ModelTree.namedCut_eq {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (i : Fin J.colors) (j : Fin N.branch.names) :
    (fun u => (N.branch.axes i).labels.chain (T.states u) = true ∧
        (N.branch.axes i).labels.member j (T.states u) = true) = T.liftCut i ((N.axes i).cut j) := by
  funext u
  apply propext
  constructor
  · rintro ⟨mark, mem⟩
    obtain ⟨a, rfl⟩ := (T.marks i u).mp mark
    exact ⟨a, rfl, (T.named_membership i a j).mp mem⟩
  · rintro ⟨a, rfl, mem⟩
    exact ⟨(T.marks i _).mpr ⟨a, rfl⟩, (T.named_membership i a j).mpr mem⟩

theorem ModelTree.boundaryCut_eq {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (V : Node → Fin N.branch.Registers → Node) (atValue : Node → DataValue)
    (atOrder : ∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y))
    (restored : ∀ u j, atValue (V u j) = T.data u j)
    (a : M.Domain) (ha : chainSpecified J (M.color a)) (i : Fin J.colors) (hi : Bool) :
    (fun u => (N.branch.axes i).labels.chain (T.states u) = true ∧
        (treeLt (V u (N.branch.axes i).rank) (V (T.node a) (N.branch.layout.boundary i hi)) ∨
          (N.branch.layout.closed i hi (T.states (T.node a)) = true ∧
            V u (N.branch.axes i).rank = V (T.node a) (N.branch.layout.boundary i hi)))) =
      T.liftCut i (modelCut (hM := hM) i hi a) := by
  have membership (b : (LinearExtension.protectedChain hM i).Point) :
      (treeLt (V (T.node b.val) (N.branch.axes i).rank) (V (T.node a) (N.branch.layout.boundary i hi)) ∨
        (N.branch.layout.closed i hi (T.states (T.node a)) = true ∧
          V (T.node b.val) (N.branch.axes i).rank = V (T.node a) (N.branch.layout.boundary i hi))) ↔
      (modelCut (hM := hM) i hi a).val b := by
    rw [atOrder, data_eq_iff atValue atOrder, restored, restored, T.rank_at, T.boundary_at a ha,
      T.closed_at a ha, cutData_lt_iff]
    have pointEq {x y : Node} : cutData x = cutData y ↔ x = y := by
      refine ⟨fun e => ?_, congrArg cutData⟩
      rcases treeLt_total x y with eq | lt | lt
      · exact eq
      · exact (order.irrefl _ (e ▸ cutData_lt_iff.mpr lt)).elim
      · exact (order.irrefl _ (e ▸ cutData_lt_iff.mpr lt)).elim
    rw [pointEq]
    cases hi
    · exact (T.codes.lo_member a b).symm
    · exact (T.codes.hi_member a b).symm
  funext u
  apply propext
  constructor
  · rintro ⟨mark, mem⟩
    obtain ⟨b, rfl⟩ := (T.marks i u).mp mark
    exact ⟨b, rfl, (membership b).mp mem⟩
  · rintro ⟨b, rfl, mem⟩
    exact ⟨(T.marks i _).mpr ⟨b, rfl⟩, (membership b).mpr mem⟩

set_option maxHeartbeats 800000 in
private theorem ModelTree.verify_cut_check {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (V : Node → Fin N.branch.Registers → Node) (atValue : Node → DataValue)
    (atOrder : ∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y))
    (restored : ∀ u j, atValue (V u j) = T.data u j)
    (upper : Bool) (t : Class J.colors) (b : Bounds J.colors N.branch.names) (i : Fin J.colors) (hi : Bool)
    (hb : N.bounds upper t = some b) :
    let B := N.branch
    (ProtectedTargetPlan.cutCheck B.layout B.table B.axes upper t b i hi).Holds B.axes T.states V := by
  let B := N.branch
  let S := LinearExtension.protectedChain hM i
  let selected := if hi then b.hi i else b.lo i
  let C := ProtectedTargetPlan.cutCheck B.layout B.table B.axes upper t b i hi
  let code := C.code B.axes
  let mask := ProtectedTargetPlan.mask B.layout B.table B.axes t
  obtain ⟨stats, _, _, _, cutBounds⟩ := N.bound_describes upper t b hb
  let summary := if hi then stats.hi i else stats.lo i
  have exactB : ExactBound (orientedOrder (!upper) S.cutOrder)
      (image (InClass J M t) (modelCut (hM := hM) i hi)) summary := by
    cases hi
    · exact stats.exactLo i
    · exact stats.exactHi i
  have named : (N.axes i).cut selected.bound = summary.bound := by
    cases hi
    · exact (cutBounds i).1
    · exact (cutBounds i).2.2.1
  have attained : selected.attained = summary.attained := by
    cases hi
    · exact (cutBounds i).2.1
    · exact (cutBounds i).2.2.2
  have namedEq : ProtectedCutQueries.namedCut code T.states = T.liftCut i summary.bound := by
    rw [← named]
    exact T.namedCut_eq i selected.bound
  have boundaryEq (a : M.Domain) (ha : InClass J M t a) :
      ProtectedCutQueries.cut code T.states V (T.node a) = T.liftCut i (modelCut (hM := hM) i hi a) :=
    T.boundaryCut_eq V atValue atOrder restored a ha.1 i hi
  have familyEq : CutExtremumQueries.familyCut code mask upper T.states V = T.liftCut i summary.bound := by
    funext u
    apply propext
    by_cases marked : (B.axes i).labels.chain (T.states u) = true
    · obtain ⟨p, rfl⟩ := (T.marks i u).mp marked
      rw [T.liftCut_at, exact_cut_bound_member S exactB]
      change (_ = true ∧ (if upper then ∃ x, mask (T.states x) = true ∧ ProtectedCutQueries.cut code T.states V x (T.node p.val)
        else ∀ x, mask (T.states x) = true → ProtectedCutQueries.cut code T.states V x (T.node p.val))) ↔ _
      simp only [show code.chain (T.states (T.node p.val)) = true from marked, true_and]
      cases upper
      · constructor
        · rintro h _ ⟨a, ha, rfl⟩
          have hm := (T.class_mask_iff t _).mpr ⟨a, ha, rfl⟩
          have hc := h (T.node a) hm
          rw [boundaryEq a ha, T.liftCut_at] at hc
          exact hc
        · intro h x hx
          obtain ⟨a, ha, rfl⟩ := (T.class_mask_iff t x).mp hx
          rw [boundaryEq a ha, T.liftCut_at]
          exact h _ ⟨a, ha, rfl⟩
      · constructor
        · rintro ⟨x, hx, hc⟩
          obtain ⟨a, ha, rfl⟩ := (T.class_mask_iff t x).mp hx
          rw [boundaryEq a ha, T.liftCut_at] at hc
          exact ⟨_, ⟨a, ha, rfl⟩, hc⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, hm⟩
          refine ⟨T.node a, (T.class_mask_iff t _).mpr ⟨a, ha, rfl⟩, ?_⟩
          rw [boundaryEq a ha, T.liftCut_at]
          exact hm
    · exact ⟨fun h => (marked h.1).elim, fun ⟨p, e, _⟩ => (marked ((T.marks i u).mpr ⟨p, e⟩)).elim⟩
  change ProtectedCutQueries.namedCut code T.states = CutExtremumQueries.familyCut code mask upper T.states V ∧
    (selected.attained = true ↔ ∃ u, mask (T.states u) = true ∧
      ProtectedCutQueries.cut code T.states V u = ProtectedCutQueries.namedCut code T.states)
  refine ⟨namedEq.trans familyEq.symm, ?_⟩
  rw [attained, exactB.attained, namedEq]
  constructor
  · rintro ⟨a, ha, eq⟩
    exact ⟨T.node a, (T.class_mask_iff t _).mpr ⟨a, ha, rfl⟩,
      (boundaryEq a ha).trans (congrArg (T.liftCut i) eq)⟩
  · rintro ⟨u, hu, eq⟩
    obtain ⟨a, ha, rfl⟩ := (T.class_mask_iff t u).mp hu
    exact ⟨a, ha, T.liftCut_injective ((boundaryEq a ha).symm.trans eq)⟩

set_option maxHeartbeats 600000 in
theorem ModelTree.verify_cut_projection {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (V : Node → Fin N.branch.Registers → Node) (atValue : Node → DataValue)
    (atOrder : ∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y))
    (restored : ∀ u j, atValue (V u j) = T.data u j) :
    let B := N.branch
    ProtectedCutPlan.Projection B.axes (ProtectedTargetPlan.cutTable B.layout B.table B.axes) T.states V := by
  let B := N.branch
  refine ⟨T.axis_diagram, ?_⟩
  intro j
  have h : ProtectedTargetPlan.cutTable B.layout B.table B.axes j ∈
      ProtectedTargetPlan.cutChecks B.layout B.table B.axes := List.getElem_mem _
  simp only [ProtectedTargetPlan.cutChecks, List.mem_flatMap] at h
  obtain ⟨upper, _, t, _, h⟩ := h
  split at h
  · simp at h
  · rename_i b hb
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
    have checks (right : Bool) := T.verify_cut_check V atValue atOrder restored upper t b i right
      (show N.bounds upper t = some b from hb)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with e | e
    · rw [e]; exact checks false
    · rw [e]; exact checks true

theorem ModelTree.accepts_target_cut_plan {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (regular : DenseProtectedChains J M) {d : Nat}
    (A : GenTreeRegAuto N.branch.States N.branch.Registers d)
    (valid : ∀ V : Node → Fin N.branch.Registers → Node, A.ValidRun T.states V)
    (accept : ∀ V : Node → Fin N.branch.Registers → Node, A.GenBuchiAccepts T.states V) :
    let B := N.branch
    ProtectedTargetRun.isNonempty B.layout B.table B.axes A = true := by
  let B := N.branch
  obtain ⟨lo, hi, bounds⟩ := T.bounded
  obtain ⟨q, V, base, exactV, localRun, cutRun, atValue, atOrder, restored⟩ :=
    ProtectedTargetRun.exists_target_cut_annotations B.layout B.table B.axes T.states T.data lo hi bounds
  apply (ProtectedTargetRun.isNonempty_iff B.layout B.table B.axes A).mpr
  refine ⟨q, V, by rw [base]; exact valid _, by rw [base]; exact accept _, ?_, cutRun, ?_⟩
  · exact T.verify_target_plan regular (baseStates q) (baseValues V) base exactV localRun atValue atOrder restored
  · rw [base]
    exact T.verify_cut_projection (baseValues (baseValues V)) atValue atOrder restored

set_option maxHeartbeats 650000 in
theorem ModelTree.verify_order_projection {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (V : Node → Fin N.branch.Registers → Node) (atValue : Node → DataValue)
    (atOrder : ∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y))
    (restored : ∀ u j, atValue (V u j) = T.data u j) :
    let B := N.branch
    ProtectedOrderPlan.Projection B.layout B.axes T.states V := by
  let B := N.branch
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i a b lt
    obtain ⟨x, hx⟩ := (T.marks i a.val).mp a.property
    obtain ⟨y, hy⟩ := (T.marks i b.val).mp b.property
    have ordered := (T.chain_order x y).mpr (hx.symm ▸ hy.symm ▸ lt)
    change treeLt (V a.val (B.axes i).rank) (V b.val (B.axes i).rank)
    rw [← hx, ← hy, atOrder, restored, restored, T.rank_at, T.rank_at, cutData_lt_iff]
    exact ((T.codes i).rank_lt x y).mp ordered
  · intro i a b lt j hi
    obtain ⟨x, hx⟩ := (T.marks i a.val).mp a.property
    obtain ⟨y, hy⟩ := (T.marks i b.val).mp b.property
    have xs := x.property.2.symm ▸ x.property.1
    have ys := y.property.2.symm ▸ y.property.1
    have ordered := (T.chain_order x y).mpr (hx.symm ▸ hy.symm ▸ lt)
    have inc : Included (modelCut (hM := hM) j hi x.val).val (modelCut (hM := hM) j hi y.val).val := by
      cases hi
      · exact (LinearExtension.protectedChain hM j).lo_mono ordered
      · exact (LinearExtension.protectedChain hM j).hi_mono ordered
    have codes : ((T.codes j).code (x.val, hi)).LE ((T.codes j).code (y.val, hi)) := by
      cases hi
      · exact ((T.codes j).included (x.val, false) (y.val, false)).mp inc
      · exact ((T.codes j).included (x.val, true) (y.val, true)).mp inc
    change treeLt (V a.val (B.layout.boundary j hi)) (V b.val (B.layout.boundary j hi)) ∨
      (V a.val (B.layout.boundary j hi) = V b.val (B.layout.boundary j hi) ∧
        (B.layout.closed j hi (T.states a.val) = false ∨ B.layout.closed j hi (T.states b.val) = true))
    rw [← hx, ← hy, atOrder, data_eq_iff atValue atOrder, restored, restored,
      T.boundary_at x.val xs, T.boundary_at y.val ys, T.closed_at x.val xs, T.closed_at y.val ys, cutData_lt_iff]
    exact codes.elim Or.inl (fun ⟨e, bits⟩ => Or.inr ⟨congrArg cutData e, bits⟩)
  · intro i a b lt
    obtain ⟨x, hx⟩ := (T.marks i a.val).mp a.property
    obtain ⟨y, hy⟩ := (T.marks i b.val).mp b.property
    have earlier := (T.inorder x.val y.val).mpr (hx.symm ▸ hy.symm ▸ lt)
    change treeLt (V a.val B.layout.precedence) (V b.val B.layout.precedence)
    rw [← hx, ← hy, atOrder, restored, restored, T.prec_at x.val, T.prec_at y.val]
    exact (D.respects x.val y.val).mp earlier
  · intro i h
    change (N.axes i).shape = .dense at h
    cases ax : N.axes i with
    | empty absent => rw [ax] at h; cases h
    | singleton point unique => rw [ax] at h; cases h
    | dense P _ _ _ =>
      let f (x : Node) := T.node (P.point x).val
      have mark (x : Node) : (B.axes i).labels.chain (T.states (f x)) = true :=
        (T.marks i _).mpr ⟨P.point x, rfl⟩
      have onto (u : Node) (h : (B.axes i).labels.chain (T.states u) = true) : ∃ x, f x = u := by
        obtain ⟨a, e⟩ := (T.marks i u).mp h
        obtain ⟨x, eq⟩ := P.onto a
        exact ⟨x, (congrArg (fun a => T.node a.val) eq).trans e⟩
      have cmp (x y : Node) : treeLt (f x) (f y) ↔ treeLt x y :=
        (T.chain_order ..).symm.trans (P.order ..)
      refine ⟨⟨f [], mark []⟩, ?_, ?_, ?_⟩
      · intro u hu
        obtain ⟨x, rfl⟩ := onto u hu
        exact ⟨f (x ++ [false]), mark _, (cmp ..).mpr (treeLt_left_subtree x [])⟩
      · intro u hu
        obtain ⟨x, rfl⟩ := onto u hu
        exact ⟨f (x ++ [true]), mark _, (cmp ..).mpr (treeLt_right_subtree x [])⟩
      · intro u v hu hv lt
        obtain ⟨x, rfl⟩ := onto u hu
        obtain ⟨y, rfl⟩ := onto v hv
        obtain ⟨z, left, right⟩ := treeLt_dense ((cmp ..).mp lt)
        exact ⟨f z, mark z, (cmp ..).mpr left, (cmp ..).mpr right⟩

theorem NamedModelBranch.type_guard {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} (N : NamedModelBranch D) :
    ProtectedPrunedDomain.protectedTypeGuard J N.branch.axes N.branch.table = true := by
  apply ProtectedPrunedDomain.protectedTypeGuard_of_model hM N.branch.axes N.branch.table
  · exact fun _ _ h => h
  · intro i
    exact ((ProtectedChainPlan.validShape_iff J i _).mp (N.allowedShape i)).2
  · intro t occupied
    obtain ⟨a, ha⟩ := (N.bounds_occupied false t).mp occupied
    have data := classLabel_at hM ha
    exact ⟨a, data.1.symm, fun i hi => (data.2.1 i).mp hi⟩

noncomputable def ModelTree.modelPoint {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (i : Fin J.colors) (p : Point N.branch.axes T.states i) : (LinearExtension.protectedChain hM i).Point :=
  Classical.choose ((T.marks i p.val).mp p.property)

theorem ModelTree.modelPoint_node {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (i : Fin J.colors) (p : Point N.branch.axes T.states i) : T.node (T.modelPoint i p).val = p.val :=
  Classical.choose_spec ((T.marks i p.val).mp p.property)

def ModelTree.markedPoint {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (i : Fin J.colors) (a : (LinearExtension.protectedChain hM i).Point) : Point N.branch.axes T.states i :=
  ⟨T.node a.val, (T.marks i _).mpr ⟨a, rfl⟩⟩

theorem ModelTree.modelPoint_markedPoint {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (i : Fin J.colors) (a : (LinearExtension.protectedChain hM i).Point) :
    T.modelPoint i (T.markedPoint i a) = a :=
  Subtype.ext (T.injective (T.modelPoint_node i (T.markedPoint i a)))

noncomputable def ModelTree.profileCut {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (i : Fin J.colors) (C : (LinearExtension.protectedChain hM i).Cut) :
    MixedFreeOrbits.Cut (N.branch.axes i).labels T.states :=
  ⟨fun p => C.val (T.modelPoint i p), by
    intro p q lt mem
    apply C.property _ mem
    apply (T.chain_order ..).mpr
    rw [T.modelPoint_node, T.modelPoint_node]
    exact lt⟩

theorem ModelTree.profileCut_included_iff {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (i : Fin J.colors) (C F : (LinearExtension.protectedChain hM i).Cut) :
    Included (T.profileCut i C).val (T.profileCut i F).val ↔ Included C.val F.val := by
  refine ⟨fun inc {_} h => ?_, fun inc {_} h => inc h⟩
  rename_i a
  have yes : (T.profileCut i F).val (T.markedPoint i a) := inc (by
    change C.val (T.modelPoint i (T.markedPoint i a))
    rwa [T.modelPoint_markedPoint])
  change F.val (T.modelPoint i (T.markedPoint i a)) at yes
  rwa [T.modelPoint_markedPoint] at yes

theorem ModelTree.named_profile_cut {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (I : MixedFreeOrbits.Interpretation N.branch.axes T.states) (i : Fin J.colors) (j : Fin N.branch.names) :
    I.namedCut i j = T.profileCut i ((N.axes i).cut j) := by
  apply Subtype.ext
  funext p
  apply propext
  let a := T.modelPoint i p
  have node := T.modelPoint_node i p
  change ((N.branch.axes i).labels.chain (T.states p.val) && (N.branch.axes i).labels.member j (T.states p.val)) = true ↔
    ((N.axes i).cut j).val a
  rw [p.property, Bool.true_and, ← node]
  exact T.named_membership i a j

/-- Every original point has a profile on the marked tree, including
points omitted from the protected marks. -/
noncomputable def ModelTree.modelProfile {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (V : Node → Fin N.branch.Registers → Node) (a : M.Domain) :
    MixedFreeOrbits.Profile J.colors N.branch.axes T.states := by
  classical
  exact ⟨M.color a, fun t => decide (aboveSet M a t), fun t => decide (belowSet M a t),
    fun i => T.profileCut i (modelCut (hM := hM) i false a),
    fun i => T.profileCut i (modelCut (hM := hM) i true a),
    fun i => (T.profileCut_included_iff ..).mpr ((LinearExtension.protectedChain hM i).lo_le_hi a),
    V (T.node a) N.branch.layout.precedence⟩

theorem ModelTree.modelProfile_precedence {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (V : Node → Fin N.branch.Registers → Node) (atValue : Node → DataValue)
    (atOrder : ∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y))
    (restored : ∀ u j, atValue (V u j) = T.data u j) (a b : M.Domain) :
    treeLt (T.modelProfile V a).prec (T.modelProfile V b).prec ↔ E.lt a b := by
  change treeLt (V (T.node a) N.branch.layout.precedence) (V (T.node b) N.branch.layout.precedence) ↔ E.lt a b
  rw [atOrder, restored, restored, T.prec_at, T.prec_at, ← D.respects]

theorem ModelTree.model_profiles_covered {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (V : Node → Fin N.branch.Registers → Node) (I : MixedFreeOrbits.Interpretation N.branch.axes T.states)
    (sorted : PrecedenceSlots.Sorted (fun j => V [] (N.branch.layout.name j))) (a : M.Domain) :
    ∃ o ∈ MixedFreeOrbits.enumerate N.branch.axes,
      MixedFreeOrbits.Realizes I (fun j => V [] (N.branch.layout.name j)) (T.modelProfile V a) o :=
  MixedFreeOrbits.profile_covered I _ sorted _

set_option maxHeartbeats 950000 in
theorem ModelTree.model_profile_admissible {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (V : Node → Fin N.branch.Registers → Node) (I : MixedFreeOrbits.Interpretation N.branch.axes T.states)
    (atValue : Node → DataValue) (atOrder : ∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y))
    (restored : ∀ u j, atValue (V u j) = T.data u j) (a : M.Domain) :
    let B := N.branch
    ProtectedRectangles.Admissible (ProtectedRectangles.Plan.ofInput J B.rectangle) I
      (fun j => V [] (B.layout.name j)) (T.modelProfile V a) ((E.data hM).anchor a) := by
  classical
  let B := N.branch
  let x := T.modelProfile V a
  let pc (j : Fin B.names) := V [] (B.layout.name j)
  let anchor := (E.data hM).anchor a
  let side (left : Bool) (p : Fin J.colors) := ProtectedPrecedence.sideType left x.color x.above x.below p = true
  have above (p : Fin J.colors) : x.above p = true ↔ (E.data hM).above a p := decide_eq_true_iff
  have below (p : Fin J.colors) : x.below p = true ↔ (E.data hM).below a p := decide_eq_true_iff
  have leftSide (p : Fin J.colors) : side true p ↔ RectLeft (E.data hM) p a := by
    change ((M.color a == p) || x.above p) = true ↔ _
    rw [Bool.or_eq_true, beq_iff_eq, above]
    rfl
  have rightSide (p : Fin J.colors) : side false p ↔ RectRight (E.data hM) p a := by
    change ((M.color a == p) || x.below p) = true ↔ _
    rw [Bool.or_eq_true, beq_iff_eq, below]
    rfl
  have prec (j : Fin B.names) : atValue (pc j) = N.prec j := (restored _ _).trans (T.names _ j)
  have current : atValue x.prec = D.precedence a := (restored _ _).trans (T.prec_at a)
  have weak (u v : Node) : treeAxisOrder.le u v ↔ order.le (atValue u) (atValue v) :=
    or_congr (data_eq_iff atValue atOrder u v) (atOrder u v)
  have sides (p r : Fin J.colors) (active : Clause.b3 p r ∈ J.clauses) :
      (side true p → (N.rectangle p r).precedence.Holds pc true x.prec ∧ (N.rectangle p r).Holds I true x anchor) ∧
      (side false r → (N.rectangle p r).precedence.Holds pc false x.prec ∧ (N.rectangle p r).Holds I false x anchor) := by
    unfold NamedModelBranch.rectangle
    split
    · rename_i absent _
      exact (absent active).elim
    · rename_i absent _
      exact ⟨fun h => (absent a ((leftSide p).mp h)).elim, fun _ => ⟨(by intro e; cases e), trivial⟩⟩
    · rename_i absent _
      exact ⟨fun _ => ⟨(by intro e; cases e), trivial⟩, fun h => (absent a ((rightSide r).mp h)).elim⟩
    · rename_i R hR
      let j := N.precName R.precedence (D.requiredPrecedence_rectangle hR)
      have atName : atValue (pc j) = R.precedence := (prec j).trans (N.precName_spec _ _)
      have leftPrec (h : RectLeft (E.data hM) p a) :
          (ProtectedPrecedence.Separator.threshold j R.strictLeft).Holds pc true x.prec := by
        have hP := R.left a h
        cases strict : R.strictLeft
        · apply (weak _ _).mpr
          rw [current, atName]
          simpa [strict] using hP
        · apply (atOrder _ _).mpr
          rw [current, atName]
          simpa [strict] using hP
      have rightPrec (h : RectRight (E.data hM) r a) :
          (ProtectedPrecedence.Separator.threshold j R.strictLeft).Holds pc false x.prec := by
        have hP := R.right a h
        cases strict : R.strictLeft
        · change treeLt (pc j) x.prec
          apply (atOrder _ _).mpr
          rw [current, atName]
          simpa [strict] using hP
        · apply (MixedProtectedBounds.direction_le false ..).mpr
          apply (weak _ _).mpr
          rw [current, atName]
          simpa [strict] using hP
      have loName (i : Fin J.colors) := N.cutName_spec i _ (D.requiredCuts_rectangle hR i).1
      have hiName (i : Fin J.colors) := N.cutName_spec i _ (D.requiredCuts_rectangle hR i).2.1
      have leftName (i : Fin J.colors) := N.cutName_spec i _ (D.requiredCuts_rectangle hR i).2.2.1
      have rightName (i : Fin J.colors) := N.cutName_spec i _ (D.requiredCuts_rectangle hR i).2.2.2
      refine ⟨?_, ?_⟩
      · intro hl
        have h := (leftSide p).mp hl
        obtain ⟨ab, bl, cuts, aLeft, aRight, _⟩ := R.cuts.leftOk a h
        refine ⟨leftPrec h, ProtectedRectangles.separated_holds_left I x anchor j R.strictLeft _ ?_ ?_ ?_ ?_ ?_ ?_⟩
        · exact fun t ht => (above t).mpr (ab (decide_eq_true_iff.mp ht))
        · exact fun t ht => decide_eq_true_iff.mpr (bl ((rightSide t).mp ht))
        · intro i
          rw [T.named_profile_cut, loName]
          exact (T.profileCut_included_iff ..).mpr (cuts i).1
        · intro i
          rw [T.named_profile_cut, hiName]
          exact (T.profileCut_included_iff ..).mpr (cuts i).2
        · intro i ha
          rw [T.named_profile_cut, leftName]
          exact (T.profileCut_included_iff ..).mpr (aLeft i ha)
        · intro i
          rw [T.named_profile_cut, rightName]
          exact (T.profileCut_included_iff ..).mpr (aRight i)
      · intro hr
        have h := (rightSide r).mp hr
        obtain ⟨ab, bl, cuts, aLeft, aRight, _⟩ := R.cuts.rightOk a h
        refine ⟨rightPrec h, ProtectedRectangles.separated_holds_right I x anchor j R.strictLeft _ ?_ ?_ ?_ ?_ ?_ ?_⟩
        · exact fun t ht => decide_eq_true_iff.mpr (ab ((leftSide t).mp ht))
        · exact fun t ht => (below t).mpr (bl (decide_eq_true_iff.mp ht))
        · intro i
          rw [T.named_profile_cut, loName]
          exact (T.profileCut_included_iff ..).mpr (cuts i).1
        · intro i
          rw [T.named_profile_cut, hiName]
          exact (T.profileCut_included_iff ..).mpr (cuts i).2
        · intro i
          rw [T.named_profile_cut, leftName]
          exact (T.profileCut_included_iff ..).mpr (aLeft i)
        · intro i ha
          rw [T.named_profile_cut, rightName]
          exact (T.profileCut_included_iff ..).mpr (aRight i ha)
  refine ⟨?_, ?_⟩
  · intro p r h
    have ok := sides p r ((ProtectedRectangles.Plan.ofInput_forced_iff J B.rectangle p r).mp h)
    exact ⟨fun hl => (ok.1 hl).1, fun hr => (ok.2 hr).1⟩
  · intro p r h
    have ok := sides p r ((ProtectedRectangles.Plan.ofInput_forced_iff J B.rectangle p r).mp h)
    exact ⟨fun hl => (ok.1 hl).2, fun hr => (ok.2 hr).2⟩

private theorem profile_eq {s r m c k : Nat} {axes : Fin m → Axis s r c} {q : Node → Fin s}
    (x y : MixedFreeOrbits.Profile k axes q)
    (color : x.color = y.color) (above : x.above = y.above) (below : x.below = y.below)
    (lo : x.lo = y.lo) (hi : x.hi = y.hi) (prec : x.prec = y.prec) : x = y := by
  cases x
  cases y
  cases color
  cases above
  cases below
  cases lo
  cases hi
  cases prec
  rfl

set_option maxHeartbeats 850000 in
theorem ModelTree.protected_profile_eq {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    {q : Node → Fin N.branch.States} (source : q = T.states)
    (V : Node → Fin N.branch.Registers → Node) (F : Family J.colors N.branch.axes q)
    (W : ProtectedTargetPlan.View N.branch.layout N.branch.table N.branch.axes q V F)
    (atValue : Node → DataValue) (atOrder : ∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y))
    (restored : ∀ u j, atValue (V u j) = T.data u j) :
    ∀ i (p : Point N.branch.axes q i),
      (source ▸ F.profile i p) = T.modelProfile V (T.modelPoint i (source ▸ p)).val := by
  classical
  subst q
  intro i p
  let a := T.modelPoint i p
  have node : T.node a.val = p.val := T.modelPoint_node i p
  have spec := a.property.2.symm ▸ a.property.1
  have tag : W.tag i p = classOf M a.val := Option.some.inj
    ((W.tagged i p).symm.trans (node ▸ T.tag_at a.val spec))
  have label := classLabel_at hM (show InClass J M (classOf M a.val) a.val from ⟨spec, rfl⟩)
  have boolEq {b c : Bool} (e : b = true ↔ c = true) : b = c := by
    cases b <;> cases c <;> simp_all
  have Compare (j : Fin J.colors) (hi : Bool) :
      (if hi then (F.profile i p).hi j else (F.profile i p).lo j) =
        T.profileCut j (modelCut (hM := hM) j hi a.val) := by
    apply Subtype.ext
    funext z
    apply propext
    refine (W.cut i p j hi z).trans ?_
    have cut := Iff.of_eq (congrFun (T.boundaryCut_eq V atValue atOrder restored a.val spec j hi) z.val)
    rw [node] at cut
    change (((N.branch.axes j).labels.chain (T.states z.val) = true ∧ _) ↔ _) at cut
    simp only [z.property, true_and] at cut
    exact cut.trans (by
      change T.liftCut j _ z.val ↔ _
      rw [← T.modelPoint_node j z, T.liftCut_at]
      rfl)
  change F.profile i p = T.modelProfile V a.val
  refine profile_eq _ _ ((F.color_eq i p).trans ((congrFun W.colors i).symm.trans a.property.2.symm))
    ?_ ?_ (funext fun j => Compare j false) (funext fun j => Compare j true) ?_
  · rw [W.above, tag]
    exact funext fun t => boolEq ((label.2.1 t).trans decide_eq_true_iff.symm)
  · rw [W.below, tag]
    exact funext fun t => boolEq ((label.2.2 t).trans decide_eq_true_iff.symm)
  · exact (W.precedence i p).symm.trans (congrArg (fun u => V u N.branch.layout.precedence) node.symm)

set_option maxHeartbeats 650000 in
theorem ModelTree.protected_profiles_admissible {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    {q : Node → Fin N.branch.States} (source : q = T.states)
    (V : Node → Fin N.branch.Registers → Node) (F : Family J.colors N.branch.axes q)
    (W : ProtectedTargetPlan.View N.branch.layout N.branch.table N.branch.axes q V F)
    (I : MixedFreeOrbits.Interpretation N.branch.axes q)
    (atValue : Node → DataValue) (atOrder : ∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y))
    (restored : ∀ u j, atValue (V u j) = T.data u j) :
    ∀ i p, ProtectedRectangles.Admissible (ProtectedRectangles.Plan.ofInput J N.branch.rectangle) I
      (fun j => V [] (N.branch.layout.name j)) (F.profile i p) (some i) := by
  subst q
  intro i p
  have profile : F.profile i p = T.modelProfile V (T.modelPoint i p).val :=
    T.protected_profile_eq rfl V F W atValue atOrder restored i p
  have ha := (T.modelPoint i p).property
  rw [profile, ← (E.anchor_iff hM _ _).mpr ha]
  exact T.model_profile_admissible V I atValue atOrder restored _

set_option maxHeartbeats 900000 in
theorem ModelTree.accepts_rectangles_plan {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (regular : DenseProtectedChains J M) :
    let B := N.branch
    ProtectedTargetRun.isNonemptyWithRectangles B.layout B.table B.axes B.base
      (ProtectedRectangles.Plan.ofInput J B.rectangle) = true := by
  let B := N.branch
  let S := ProtectedRectangles.Plan.ofInput J B.rectangle
  obtain ⟨lo, hi, bounds⟩ := T.bounded
  obtain ⟨q, V, base, exactV, localRun, cutRun, orderRun, atValue, atOrder, restored⟩ :=
    ProtectedTargetRun.exists_order_annotations B.layout B.table B.axes T.states T.data lo hi bounds
  let q₀ := baseStates (baseStates (baseStates q))
  let V₀ := baseValues (baseValues (baseValues V))
  have cuts : ProtectedCutPlan.Projection B.axes (ProtectedTargetPlan.cutTable B.layout B.table B.axes) q₀ V₀ := by
    rw [show q₀ = T.states from base]
    exact T.verify_cut_projection V₀ atValue atOrder restored
  have ordering : ProtectedOrderPlan.Projection B.layout B.axes q₀ V₀ := by
    rw [show q₀ = T.states from base]
    exact T.verify_order_projection V₀ atValue atOrder restored
  have P := T.verify_target_plan regular (baseStates (baseStates q)) (baseValues (baseValues V))
    base exactV localRun atValue atOrder restored
  let I := MixedFreeOrbits.Interpretation.ofProjection cuts ordering.density
  let W := ProtectedTargetPlan.viewOfRegisters P ⟨ordering.ordering, P.profiles⟩
  let cert := ProtectedTargetPlan.certify P cuts I W
  have admissible := T.protected_profiles_admissible base V₀ _ W I atValue atOrder restored
  have rect := ProtectedRectangles.protectedCheck_of_admissible cert S admissible
  have prec := (ProtectedPrecedence.protectedCheck_iff cert P.sorted S.precedence).mpr
    (fun i p => (admissible i p).1)
  have orderRunOk := (ProtectedTargetRun.isNonemptyWithOrder_iff B.layout B.table B.axes B.base).mpr
    ⟨q, V, ⟨rfl, fun _ => rfl⟩, fun _ j => Fin.elim0 j, P, cutRun, cuts, orderRun, ordering⟩
  exact Bool.and_eq_true_iff.mpr ⟨rect, Bool.and_eq_true_iff.mpr ⟨prec, orderRunOk⟩⟩

/-- A satisfiable input has an enumerated branch accepted by the target,
cut, protected-chain order, type, and B3 rectangle checks. -/
theorem satisfiable_has_rectangles_run (J : Decision.ProtectedInput) (sat : Decision.ProtectedSat J) :
    ∃ B ∈ enumerate J.val.colors,
      (List.finRange J.val.colors).all (fun i => ProtectedChainPlan.validShape J.val i (B.shape i)) = true ∧
      ProtectedPrunedDomain.protectedTypeGuard J.val B.axes B.table = true ∧
      ProtectedTargetRun.isNonemptyWithRectangles B.layout B.table B.axes B.base
        (ProtectedRectangles.Plan.ofInput J.val B.rectangle) = true := by
  obtain ⟨_, _, _, _, N, regular, ⟨enum⟩, mem⟩ := satisfiable_has_named_branch J sat
  obtain ⟨T⟩ := exists_model_tree N enum
  exact ⟨N.branch, mem, List.all_eq_true.mpr (fun i _ => N.allowedShape i), N.type_guard,
    T.accepts_rectangles_plan regular⟩

theorem ModelTree.free_orbit_allowed {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (V : Node → Fin N.branch.Registers → Node) (I : MixedFreeOrbits.Interpretation N.branch.axes T.states)
    (atValue : Node → DataValue) (atOrder : ∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y))
    (restored : ∀ u j, atValue (V u j) = T.data u j)
    (sorted : PrecedenceSlots.Sorted (fun j => V [] (N.branch.layout.name j))) (a : M.Domain)
    (free : ¬ chainSpecified J (M.color a)) (o : CutOrbits.FreeOrbit J.colors J.colors N.branch.names)
    (orbit : MixedFreeOrbits.Realizes I (fun j => V [] (N.branch.layout.name j)) (T.modelProfile V a) o) :
    let B := N.branch
    ProtectedRectangles.filter B.axes (ProtectedRectangles.Plan.ofInput J B.rectangle)
      (ProtectedPrunedDomain.admissibleFree J (fun _ => true)) o = true := by
  classical
  have anchor : (E.data hM).anchor a = none := by
    change (if chainSpecified J (M.color a) then some (M.color a) else none) = none
    simp [free]
  have admits := T.model_profile_admissible V I atValue atOrder restored a
  have col : M.color a = o.color := orbit.color
  have ab (t : Fin J.colors) (ht : o.above t = true) : aboveSet M a t := by
    have h : (T.modelProfile V a).above t = true := (congrFun orbit.above t).trans ht
    exact decide_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨ProtectedPrunedDomain.admissibleFree_of_model hM _ o a col free rfl ab,
    (ProtectedRectangles.freeCheck_iff sorted orbit _).mpr (anchor ▸ admits)⟩

theorem ModelTree.profileCut_below_iff {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (i : Fin J.colors) (C F : (LinearExtension.protectedChain hM i).Cut) :
    Below (T.profileCut i C).val (T.profileCut i F).val ↔ Below C.val F.val := by
  rw [show Below (T.profileCut i C).val (T.profileCut i F).val ↔
    Included (T.profileCut i C).val (T.profileCut i F).val ∧
      ∃ x, (T.profileCut i F).val x ∧ ¬ (T.profileCut i C).val x from Iff.rfl,
    T.profileCut_included_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨p, hp, hn⟩
    exact ⟨T.modelPoint i p, hp, hn⟩
  · rintro ⟨p, hp, hn⟩
    refine ⟨T.markedPoint i p, ?_, ?_⟩
    · change F.val (T.modelPoint i (T.markedPoint i p)); rwa [T.modelPoint_markedPoint]
    · change ¬ C.val (T.modelPoint i (T.markedPoint i p)); rwa [T.modelPoint_markedPoint]

/-- Transfer an original comparison to the two profiles represented on the
marked tree. The free witness relation uses the same two cuts at every axis. -/
theorem ModelTree.model_profile_Q {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (V : Node → Fin N.branch.Registers → Node) (atValue : Node → DataValue)
    (atOrder : ∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y))
    (restored : ∀ u j, atValue (V u j) = T.data u j) {a b : M.Domain} (lt : M.lt a b) :
    let F := MixedOrbitPruning.freeData (axes := N.branch.axes) (q := T.states) (E.data hM).forced
    F.Q (T.modelProfile V a) (T.modelProfile V b) := by
  classical
  obtain ⟨⟨after, before⟩, mono, _, prec⟩ := E.actual_Q hM lt
  have above (a : M.Domain) (t : Fin J.colors) :
      (T.modelProfile V a).above t = true ↔ (E.data hM).above a t := decide_eq_true_iff
  have below (a : M.Domain) (t : Fin J.colors) :
      (T.modelProfile V a).below t = true ↔ (E.data hM).below a t := decide_eq_true_iff
  refine ⟨⟨fun {t} h => (above a t).mpr (after (h.imp id (above b t).mp)),
    fun {t} h => (below b t).mpr (before (h.imp id (below a t).mp))⟩, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(T.profileCut_included_iff i (modelCut i false a) (modelCut i false b)).mpr (mono i).1,
      (T.profileCut_included_iff i (modelCut i true a) (modelCut i true b)).mpr (mono i).2⟩
  · exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  · exact (T.modelProfile_precedence V atValue atOrder restored a b).mpr prec

theorem ModelTree.model_profile_free_incomparable {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (V : Node → Fin N.branch.Registers → Node) {a b : M.Domain} (inc : Incomparable M a b) :
    let F := MixedOrbitPruning.freeData (axes := N.branch.axes) (q := T.states) (E.data hM).forced
    let x := T.modelProfile V a
    let y := T.modelProfile V b
    ¬ F.F x y ∧ ¬ F.F y x ∧ ¬ F.Separated x y ∧ ¬ F.Separated y x := by
  classical
  let F := MixedOrbitPruning.freeData (axes := N.branch.axes) (q := T.states) (E.data hM).forced
  have forced (a b : M.Domain) (h : F.F (T.modelProfile V a) (T.modelProfile V b)) : M.lt a b := by
    obtain ⟨p, r, ab, bl, rule⟩ := h
    exact E.forced_actual hM ⟨p, r, ab.imp id decide_eq_true_iff.mp, bl.imp id decide_eq_true_iff.mp, rule⟩
  have separated (a b : M.Domain) (h : F.Separated (T.modelProfile V a) (T.modelProfile V b)) : M.lt a b := by
    obtain ⟨i, hi⟩ := h
    exact E.separated_actual hM ⟨i, (T.profileCut_below_iff i (modelCut i true a) (modelCut i false b)).mp hi⟩
  exact ⟨fun h => inc.2.1 (forced a b h), fun h => inc.2.2 (forced b a h),
    fun h => inc.2.1 (separated a b h), fun h => inc.2.2 (separated b a h)⟩

noncomputable def ModelTree.modelVertex {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (V : Node → Fin N.branch.Registers → Node) (a : M.Domain) : Vertex J.colors N.branch.axes T.states := by
  classical
  exact if h : chainSpecified J (M.color a) then
    .inr ⟨M.color a, T.markedPoint (M.color a) ⟨a, h, rfl⟩⟩
  else .inl (T.modelProfile V a)

theorem ModelTree.modelVertex_free {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (V : Node → Fin N.branch.Registers → Node) (a : M.Domain) (h : ¬ chainSpecified J (M.color a)) :
    T.modelVertex V a = .inl (T.modelProfile V a) := by simp only [ModelTree.modelVertex, dite_eq_right h]

theorem ModelTree.modelVertex_protected {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (V : Node → Fin N.branch.Registers → Node) (i : Fin J.colors)
    (a : (LinearExtension.protectedChain hM i).Point) :
    T.modelVertex V a.val = .inr ⟨i, T.markedPoint i a⟩ := by
  rcases a with ⟨a, h, e⟩
  subst i
  simp only [ModelTree.modelVertex, dite_eq_left h]

theorem ModelTree.modelVertex_view {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (V : Node → Fin N.branch.Registers → Node) (F : Family J.colors N.branch.axes T.states)
    (W : ProtectedTargetPlan.View N.branch.layout N.branch.table N.branch.axes T.states V F)
    (atValue : Node → DataValue) (atOrder : ∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y))
    (restored : ∀ u j, atValue (V u j) = T.data u j) (a : M.Domain) :
    F.view (T.modelVertex V a) = T.modelProfile V a := by
  by_cases h : chainSpecified J (M.color a)
  · let p : (LinearExtension.protectedChain hM (M.color a)).Point := ⟨a, h, rfl⟩
    rw [show T.modelVertex V a = .inr ⟨M.color a, T.markedPoint (M.color a) p⟩ from T.modelVertex_protected V _ p]
    have eq : F.profile (M.color a) (T.markedPoint (M.color a) p) =
        T.modelProfile V (T.modelPoint _ (T.markedPoint _ p)).val :=
      T.protected_profile_eq rfl V F W atValue atOrder restored _ _
    simpa only [Family.view, T.modelPoint_markedPoint] using eq
  · rw [T.modelVertex_free V a h]
    rfl

theorem ModelTree.modelVertex_anchor {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (V : Node → Fin N.branch.Registers → Node) (F : Family J.colors N.branch.axes T.states)
    (forced : Fin J.colors → Fin J.colors → Prop) (a : M.Domain) :
    (F.data forced).anchor (T.modelVertex V a) = (E.data hM).anchor a := by
  classical
  by_cases h : chainSpecified J (M.color a)
  · let p : (LinearExtension.protectedChain hM (M.color a)).Point := ⟨a, h, rfl⟩
    rw [show T.modelVertex V a = .inr ⟨M.color a, T.markedPoint (M.color a) p⟩ from T.modelVertex_protected V _ p]
    exact ((E.anchor_iff hM a _).mpr ⟨h, rfl⟩).symm
  · rw [T.modelVertex_free V a h]
    change none = if chainSpecified J (M.color a) then some (M.color a) else none
    simp [h]

theorem ModelTree.modelVertex_Q {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (V : Node → Fin N.branch.Registers → Node) (F : Family J.colors N.branch.axes T.states)
    (W : ProtectedTargetPlan.View N.branch.layout N.branch.table N.branch.axes T.states V F)
    (atValue : Node → DataValue) (atOrder : ∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y))
    (restored : ∀ u j, atValue (V u j) = T.data u j) (forced : Fin J.colors → Fin J.colors → Prop)
    {a b : M.Domain} (lt : M.lt a b) : (F.data forced).Q (T.modelVertex V a) (T.modelVertex V b) := by
  classical
  let x := T.modelVertex V a
  let y := T.modelVertex V b
  have ha := T.modelVertex_view V F W atValue atOrder restored a
  have hb := T.modelVertex_view V F W atValue atOrder restored b
  obtain ⟨⟨after, before⟩, mono, ⟨fromA, toB⟩, prec⟩ := E.actual_Q hM lt
  have above (a : M.Domain) (t : Fin J.colors) :
      (T.modelProfile V a).above t = true ↔ (E.data hM).above a t := decide_eq_true_iff
  have below (a : M.Domain) (t : Fin J.colors) :
      (T.modelProfile V a).below t = true ↔ (E.data hM).below a t := decide_eq_true_iff
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro t h
    change (F.view x).above t = true
    change ((F.view y).color = t ∨ (F.view y).above t = true) at h
    rw [hb] at h
    rw [ha, above]
    exact after (h.imp id (above b t).mp)
  · intro t h
    change (F.view y).below t = true
    change ((F.view x).color = t ∨ (F.view x).below t = true) at h
    rw [ha] at h
    rw [hb, below]
    exact before (h.imp id (below a t).mp)
  · intro i
    change Included ((F.view x).lo i).val ((F.view y).lo i).val ∧
      Included ((F.view x).hi i).val ((F.view y).hi i).val
    rw [ha, hb]
    exact ⟨(T.profileCut_included_iff i (modelCut i false a) (modelCut i false b)).mpr (mono i).1,
      (T.profileCut_included_iff i (modelCut i true a) (modelCut i true b)).mpr (mono i).2⟩
  · intro i h
    change Included ((F.view x).hi i).val ((F.view y).lo i).val
    rw [ha, hb]
    exact (T.profileCut_included_iff i (modelCut i true a) (modelCut i false b)).mpr
      (fromA i ((T.modelVertex_anchor V F forced a).symm ▸ h))
  · intro i h
    change Included ((F.view x).hi i).val ((F.view y).lo i).val
    rw [ha, hb]
    exact (T.profileCut_included_iff i (modelCut i true a) (modelCut i false b)).mpr
      (toB i ((T.modelVertex_anchor V F forced b).symm ▸ h))
  · change treeLt (F.view x).prec (F.view y).prec
    rw [ha, hb]
    exact (T.modelProfile_precedence V atValue atOrder restored a b).mpr prec

set_option maxHeartbeats 1250000 in
/-- Every original free point has a representative in the actual greatest
fixed point used by the branch compiler. -/
theorem ModelTree.free_profiles_survive {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (V : Node → Fin N.branch.Registers → Node) (I : MixedFreeOrbits.Interpretation N.branch.axes T.states)
    (F : Family J.colors N.branch.axes T.states)
    (W : ProtectedTargetPlan.View N.branch.layout N.branch.table N.branch.axes T.states V F)
    (atValue : Node → DataValue) (atOrder : ∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y))
    (restored : ∀ u j, atValue (V u j) = T.data u j)
    (sorted : PrecedenceSlots.Sorted (fun j => V [] (N.branch.layout.name j)))
    (H : Certified I (fun j => V [] (N.branch.layout.name j)) N.branch.table F) :
    let B := N.branch
    let S := ProtectedRectangles.Plan.ofInput J B.rectangle
    let allowed := ProtectedRectangles.filter B.axes S (ProtectedPrunedDomain.admissibleFree J (fun _ => true))
    let tests := ProtectedPrunedDomain.branchTests B.axes B.table S
    ∀ a, ¬ chainSpecified J (M.color a) →
      ∃ u : ProtectedPrunedDomain.Free J I (fun j => V [] (B.layout.name j)) allowed tests,
        u.val.val = T.modelProfile V a := by
  classical
  let B := N.branch
  let S := ProtectedRectangles.Plan.ofInput J B.rectangle
  let pc (j : Fin B.names) := V [] (B.layout.name j)
  let allowed := ProtectedRectangles.filter B.axes S (ProtectedPrunedDomain.admissibleFree J (fun _ => true))
  let tests := ProtectedPrunedDomain.branchTests B.axes B.table S
  let forced (p r : Fin J.colors) := S.forced p r = true
  have forcedEq : forced = (E.data hM).forced := by
    funext p r
    exact propext (ProtectedRectangles.Plan.ofInput_forced_iff J B.rectangle p r)
  let X := MixedOrbitPruning.Domain I pc allowed
  let C : MixedOrbitPruning.Certified J I pc allowed forced tests :=
    pruningCertificate J H sorted allowed S.forced
  let orig (x : X) := ∃ a, ¬ chainSpecified J (M.color a) ∧ x.val = T.modelProfile V a
  have represented (a : M.Domain) (free : ¬ chainSpecified J (M.color a)) : ∃ x : X, x.val = T.modelProfile V a := by
    obtain ⟨o, listed, real⟩ := T.model_profiles_covered V I sorted a
    have permit : allowed o = true := T.free_orbit_allowed V I atValue atOrder restored sorted a free o real
    have e : o ∈ MixedOrbitPruning.entries B.axes allowed := List.mem_filter.mpr ⟨listed, permit⟩
    obtain ⟨i, hi, eq⟩ := List.getElem_of_mem e
    refine ⟨⟨T.modelProfile V a, ⟨⟨i, hi⟩, ?_⟩⟩, rfl⟩
    change MixedFreeOrbits.Realizes I pc (T.modelProfile V a) (MixedOrbitPruning.entries B.axes allowed)[i]
    rwa [eq]
  have mixed (a b : M.Domain) (free : ¬ chainSpecified J (M.color a))
      (anchored : chainSpecified J (M.color b)) (upper : Bool) (dest : List (Fin J.colors))
      (color : M.color b ∈ dest) (dir : if upper then M.lt a b else M.lt b a) :
      HasComparison F upper dest (T.modelProfile V a) := by
    let t := M.color b
    let p : (LinearExtension.protectedChain hM t).Point := ⟨b, anchored, rfl⟩
    refine ⟨t, T.markedPoint t p, (congrFun W.colors t) ▸ color, ?_⟩
    apply (comparison_iff_Q F forced _ _ _ upper).mpr
    have af := T.modelVertex_free V a free
    have bp : T.modelVertex V b = .inr ⟨t, T.markedPoint t p⟩ := T.modelVertex_protected V t p
    cases upper
    · have Q := T.modelVertex_Q V F W atValue atOrder restored forced (show M.lt b a from dir)
      rwa [bp, af] at Q
    · have Q := T.modelVertex_Q V F W atValue atOrder restored forced (show M.lt a b from dir)
      rwa [af, bp] at Q
  have gap (a b : M.Domain) (anchored : chainSpecified J (M.color b)) (dest : List (Fin J.colors))
      (color : M.color b ∈ dest) (inc : Incomparable M a b) : HasGap F dest (T.modelProfile V a) := by
    let t := M.color b
    let p : (LinearExtension.protectedChain hM t).Point := ⟨b, anchored, rfl⟩
    refine ⟨t, T.markedPoint t p, (congrFun W.colors t) ▸ color, ?_⟩
    change (¬ M.lt (T.modelPoint t (T.markedPoint t p)).val a) ∧
      ¬ M.lt a (T.modelPoint t (T.markedPoint t p)).val
    rw [T.modelPoint_markedPoint]
    exact ⟨inc.2.2, inc.2.1⟩
  have closed : (MixedOrbitPruning.quotient C sorted).Closed orig := by
    intro x hx e need
    obtain ⟨a, free, eq⟩ := hx
    have need' : MixedOrbitPruning.requires (M.color a) J.clauses[e.val] = true := by
      change MixedOrbitPruning.requires (MixedOrbitPruning.descriptor B.axes allowed
        (MixedOrbitPruning.index x)).color J.clauses[e.val] = true at need
      rw [← (MixedOrbitPruning.index_realizes x).color, eq] at need
      exact need
    have clMem := List.getElem_mem (l := J.clauses) e.isLt
    have step : HasWitness F (T.modelProfile V a) J.clauses[e.val] ∨
        ∃ b, ¬ chainSpecified J (M.color b) ∧
          MixedOrbitPruning.Witness forced (T.modelProfile V a) J.clauses[e.val] (T.modelProfile V b) := by
      rw [forcedEq]
      cases he : J.clauses[e.val] <;> rw [he] at clMem need' <;>
        simp only [MixedOrbitPruning.requires, Bool.false_eq_true, beq_iff_eq] at need'
      case b6 src dest =>
        obtain ⟨b, hb, lt⟩ := hM _ clMem a need'
        by_cases bp : chainSpecified J (M.color b)
        · exact Or.inl ⟨need', mixed a b free bp true dest hb lt⟩
        · exact Or.inr ⟨b, bp, need', hb, T.model_profile_Q V atValue atOrder restored lt⟩
      case b7 src dest =>
        obtain ⟨b, hb, lt⟩ := hM _ clMem a need'
        by_cases bp : chainSpecified J (M.color b)
        · exact Or.inl ⟨need', mixed a b free bp false dest hb lt⟩
        · exact Or.inr ⟨b, bp, need', hb, T.model_profile_Q V atValue atOrder restored lt⟩
      case b8 src dest =>
        obtain ⟨b, hb, inc⟩ := hM _ clMem a need'
        by_cases bp : chainSpecified J (M.color b)
        · exact Or.inl ⟨need', gap a b bp dest hb inc⟩
        · exact Or.inr ⟨b, bp, need', hb, T.model_profile_free_incomparable V inc⟩
    change HasWitness F x.val J.clauses[e.val] ∨
      ∃ y : X, orig y ∧ MixedOrbitPruning.Witness forced x.val J.clauses[e.val] y.val
    rcases step with hp | ⟨b, bf, w⟩
    · exact Or.inl (eq.symm ▸ hp)
    · obtain ⟨y, ey⟩ := represented b bf
      exact Or.inr ⟨y, ⟨b, bf, ey⟩, eq.symm ▸ ey.symm ▸ w⟩
  change ∀ a, ¬ chainSpecified J (M.color a) →
    ∃ u : ProtectedPrunedDomain.Free J I pc allowed tests, u.val.val = T.modelProfile V a
  intro a free
  obtain ⟨x, eq⟩ := represented a free
  exact ⟨⟨x, (MixedOrbitPruning.greatest_expansion C sorted).2 orig closed x ⟨a, free, eq⟩⟩, eq⟩

set_option maxHeartbeats 900000 in
theorem ModelTree.global_checks {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (V : Node → Fin N.branch.Registers → Node) (I : MixedFreeOrbits.Interpretation N.branch.axes T.states)
    (F : Family J.colors N.branch.axes T.states)
    (W : ProtectedTargetPlan.View N.branch.layout N.branch.table N.branch.axes T.states V F)
    (atValue : Node → DataValue) (atOrder : ∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y))
    (restored : ∀ u j, atValue (V u j) = T.data u j)
    (sorted : PrecedenceSlots.Sorted (fun j => V [] (N.branch.layout.name j)))
    (H : Certified I (fun j => V [] (N.branch.layout.name j)) N.branch.table F) :
    let B := N.branch
    let S := ProtectedRectangles.Plan.ofInput J B.rectangle
    let allowed := ProtectedRectangles.filter B.axes S (ProtectedPrunedDomain.admissibleFree J (fun _ => true))
    ProtectedPrunedDomain.globalCheck J B.axes B.table allowed (ProtectedPrunedDomain.branchTests B.axes B.table S) = true := by
  classical
  let B := N.branch
  let S := ProtectedRectangles.Plan.ofInput J B.rectangle
  let pc (j : Fin B.names) := V [] (B.layout.name j)
  let allowed := ProtectedRectangles.filter B.axes S (ProtectedPrunedDomain.admissibleFree J (fun _ => true))
  let tests := ProtectedPrunedDomain.branchTests B.axes B.table S
  let forced (p r : Fin J.colors) := S.forced p r = true
  let C : MixedOrbitPruning.Certified J I pc allowed forced tests :=
    pruningCertificate J H sorted allowed S.forced
  let A := ProtectedPrunedDomain.data (I := I) (pc := pc) (allowed := allowed) (T := tests) F forced
  have group (a : M.Domain) : ∃ x, A.color x = M.color a := by
    by_cases h : chainSpecified J (M.color a)
    · refine ⟨.inr ⟨M.color a, T.markedPoint _ ⟨a, h, rfl⟩⟩, ?_⟩
      exact (F.color_eq ..).trans (congrFun W.colors _).symm
    · obtain ⟨u, hu⟩ := T.free_profiles_survive V I F W atValue atOrder restored sorted H a h
      refine ⟨.inl u, ?_⟩
      change u.val.val.color = M.color a
      rw [hu]
      rfl
  apply (ProtectedPrunedDomain.globalCheck_iff H C sorted).mpr
  refine ⟨?_, ?_⟩
  · obtain ⟨a⟩ := M.nonempty
    obtain ⟨x, _⟩ := group a
    exact ⟨x⟩
  · intro cl mem
    cases cl <;> try exact True.intro
    case b10 colors =>
      obtain ⟨a, ca⟩ := hM _ mem
      obtain ⟨x, eq⟩ := group a
      exact ⟨x, eq.symm ▸ ca⟩
    case b9 colors =>
      intro x
      cases x with
      | inr p =>
        have agree : A.color (.inr p) = M.color (T.modelPoint p.1 p.2).val :=
          (F.color_eq p.1 p.2).trans ((congrFun W.colors p.1).symm.trans (T.modelPoint p.1 p.2).property.2.symm)
        exact agree.symm ▸ hM _ mem (T.modelPoint p.1 p.2).val
      | inl u =>
        let j := MixedOrbitPruning.index u.val
        let o := MixedOrbitPruning.descriptor B.axes allowed j
        have listed : o ∈ MixedOrbitPruning.entries B.axes allowed := List.getElem_mem j.isLt
        have permitted : allowed o = true := (List.mem_filter.mp listed).2
        have guard : ProtectedPrunedDomain.admissibleFree J (fun _ => true) o = true :=
          (Bool.and_eq_true_iff.mp permitted).1
        have agree : A.color (.inl u) = o.color := (MixedOrbitPruning.index_realizes u.val).color
        exact agree.symm ▸ ProtectedPrunedDomain.admissibleFree_color guard mem

theorem ModelTree.markedPoint_modelPoint {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (i : Fin J.colors) (a : Point N.branch.axes T.states i) : T.markedPoint i (T.modelPoint i a) = a :=
  Subtype.ext (T.modelPoint_node i a)

theorem ModelTree.entangled_order {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (V : Node → Fin N.branch.Registers → Node) (F : Family J.colors N.branch.axes T.states)
    (W : ProtectedTargetPlan.View N.branch.layout N.branch.table N.branch.axes T.states V F)
    (atValue : Node → DataValue) (atOrder : ∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y))
    (restored : ∀ u j, atValue (V u j) = T.data u j) (forced : Fin J.colors → Fin J.colors → Prop)
    (i j : Fin J.colors) (a : Point N.branch.axes T.states i) (b : Point N.branch.axes T.states j)
    (lt : treeLt a.val b.val)
    (need : ProtectedEntanglementPlan.required J.clauses (F.profile i a).color (F.profile j b).color = true) :
    (F.data forced).Q (.inr ⟨i, a⟩) (.inr ⟨j, b⟩) := by
  let x := T.modelPoint i a
  let y := T.modelPoint j b
  have nx : T.node x.val = a.val := T.modelPoint_node i a
  have ny : T.node y.val = b.val := T.modelPoint_node j b
  have eXY : E.lt x.val y.val := (T.inorder ..).mpr (nx.symm ▸ ny.symm ▸ lt)
  have colors (t) (c : Point N.branch.axes T.states t) : (F.profile t c).color = t :=
    (F.color_eq t c).trans (congrFun W.colors t).symm
  rw [colors, colors] at need
  simp only [ProtectedEntanglementPlan.required, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.contains_iff_mem] at need
  have comparable : M.lt x.val y.val ∨ M.lt y.val x.val := by
    rcases need with (⟨same, cl⟩ | cl) | cl
    · exact hM _ cl x.val y.val x.property.2 (y.property.2.trans same.symm)
        (fun e => E.irrefl _ (e ▸ eXY))
    · exact hM _ cl x.val y.val x.property.2 y.property.2
    · exact (hM _ cl y.val x.val y.property.2 x.property.2).symm
  have actual : M.lt x.val y.val := comparable.resolve_right fun h =>
    E.irrefl _ (E.trans eXY (E.extendsOrder h))
  have q := T.modelVertex_Q V F W atValue atOrder restored forced actual
  rw [T.modelVertex_protected V i x, T.modelVertex_protected V j y,
    T.markedPoint_modelPoint, T.markedPoint_modelPoint] at q
  exact q

set_option maxHeartbeats 900000 in
theorem ModelTree.included_codes {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (V : Node → Fin N.branch.Registers → Node) (F : Family J.colors N.branch.axes T.states)
    (W : ProtectedTargetPlan.View N.branch.layout N.branch.table N.branch.axes T.states V F)
    (atValue : Node → DataValue) (atOrder : ∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y))
    (restored : ∀ u j, atValue (V u j) = T.data u j)
    (i j : Fin J.colors) (a : Point N.branch.axes T.states i) (b : Point N.branch.axes T.states j)
    (f : Fin J.colors) (lh rh : Bool)
    (inc : Included (if lh then (F.profile i a).hi f else (F.profile i a).lo f).val
      (if rh then (F.profile j b).hi f else (F.profile j b).lo f).val) :
    (ProtectedTargetPlan.code N.branch.layout T.states V f lh a.val).LE
      (ProtectedTargetPlan.code N.branch.layout T.states V f rh b.val) := by
  let x := T.modelPoint i a
  let y := T.modelPoint j b
  have nx : T.node x.val = a.val := T.modelPoint_node i a
  have ny : T.node y.val = b.val := T.modelPoint_node j b
  have xs : chainSpecified J (M.color x.val) := x.property.2.symm ▸ x.property.1
  have ys : chainSpecified J (M.color y.val) := y.property.2.symm ▸ y.property.1
  have fx : F.profile i a = T.modelProfile V x.val := T.protected_profile_eq rfl V F W atValue atOrder restored i a
  have fy : F.profile j b = T.modelProfile V y.val := T.protected_profile_eq rfl V F W atValue atOrder restored j b
  have incM : Included (modelCut (hM := hM) f lh x.val).val (modelCut (hM := hM) f rh y.val).val := by
    rw [fx, fy] at inc
    cases lh <;> cases rh <;> exact (T.profileCut_included_iff f _ _).mp inc
  have bound : ((T.codes f).code (x.val, lh)).LE ((T.codes f).code (y.val, rh)) := by
    cases lh <;> cases rh <;> exact ((T.codes f).included _ _).mp incM
  unfold CutEncoding.Code.LE ProtectedTargetPlan.code
  rw [← nx, ← ny, atOrder, data_eq_iff atValue atOrder, restored, restored,
    T.boundary_at x.val xs, T.boundary_at y.val ys, T.closed_at x.val xs, T.closed_at y.val ys, cutData_lt_iff]
  exact bound.elim Or.inl (fun ⟨e, bits⟩ => Or.inr ⟨congrArg cutData e, bits⟩)

theorem ModelTree.protected_ordered {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (V : Node → Fin N.branch.Registers → Node) (F : Family J.colors N.branch.axes T.states)
    (W : ProtectedTargetPlan.View N.branch.layout N.branch.table N.branch.axes T.states V F)
    (atValue : Node → DataValue) (atOrder : ∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y))
    (restored : ∀ u j, atValue (V u j) = T.data u j) : ProtectedIncomparablePlan.Ordered F := by
  intro i j a b lt
  let x := T.modelPoint i a
  let y := T.modelPoint j b
  have fx : F.profile i a = T.modelProfile V x.val := T.protected_profile_eq rfl V F W atValue atOrder restored i a
  have fy : F.profile j b = T.modelProfile V y.val := T.protected_profile_eq rfl V F W atValue atOrder restored j b
  rw [fx, fy, T.modelProfile_precedence V atValue atOrder restored, T.inorder,
    T.modelPoint_node i a, T.modelPoint_node j b]
  exact lt

set_option maxHeartbeats 1400000 in
theorem ModelTree.protected_witnesses {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (V : Node → Fin N.branch.Registers → Node) (I : MixedFreeOrbits.Interpretation N.branch.axes T.states)
    (F : Family J.colors N.branch.axes T.states)
    (W : ProtectedTargetPlan.View N.branch.layout N.branch.table N.branch.axes T.states V F)
    (atValue : Node → DataValue) (atOrder : ∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y))
    (restored : ∀ u j, atValue (V u j) = T.data u j)
    (sorted : PrecedenceSlots.Sorted (fun j => V [] (N.branch.layout.name j)))
    (H : Certified I (fun j => V [] (N.branch.layout.name j)) N.branch.table F)
    (forced : Fin J.colors → Fin J.colors → Prop) (i : Fin J.colors) (a : Point N.branch.axes T.states i)
    (cl : Clause J.colors) (mem : cl ∈ J.clauses) :
    let B := N.branch
    let S := ProtectedRectangles.Plan.ofInput J B.rectangle
    let allowed := ProtectedRectangles.filter B.axes S (ProtectedPrunedDomain.admissibleFree J (fun _ => true))
    let free := ProtectedPrunedDomain.retainedOrbits J B.axes allowed (ProtectedPrunedDomain.branchTests B.axes B.table S)
    (ProtectedComparisonPlan.ClauseHolds F forced i a cl ∨
      ProtectedTargetRun.FreeComparisonTarget I (fun j => V [] (B.layout.name j)) F forced free i a cl) ∧
    (ProtectedIncomparablePlan.ClauseHolds F i a cl ∨
      ProtectedTargetRun.FreeB8Target I (fun j => V [] (B.layout.name j)) free i a cl) := by
  classical
  let B := N.branch
  let S := ProtectedRectangles.Plan.ofInput J B.rectangle
  let allowed := ProtectedRectangles.filter B.axes S (ProtectedPrunedDomain.admissibleFree J (fun _ => true))
  let free := ProtectedPrunedDomain.retainedOrbits J B.axes allowed (ProtectedPrunedDomain.branchTests B.axes B.table S)
  let x := T.modelPoint i a
  have xa : T.modelVertex V x.val = .inr ⟨i, a⟩ := by
    rw [T.modelVertex_protected V i x, T.markedPoint_modelPoint]
  have fx : F.profile i a = T.modelProfile V x.val := T.protected_profile_eq rfl V F W atValue atOrder restored i a
  have color : (F.profile i a).color = M.color x.val := congrArg MixedFreeOrbits.Profile.color fx
  have retained (b : M.Domain) (hf : ¬ chainSpecified J (M.color b)) :
      ∃ o ∈ free, MixedFreeOrbits.Realizes I (fun j => V [] (B.layout.name j)) (T.modelProfile V b) o := by
    obtain ⟨u, hu⟩ := T.free_profiles_survive V I F W atValue atOrder restored sorted H b hf
    let v := MixedOrbitPruning.index u.val
    refine ⟨MixedOrbitPruning.descriptor B.axes allowed v, List.mem_map.mpr ⟨v, u.property, rfl⟩, ?_⟩
    rw [← hu]
    exact MixedOrbitPruning.index_realizes u.val
  have anchored (b : M.Domain) (hb : chainSpecified J (M.color b)) :
      ∃ p : Point B.axes T.states (M.color b),
        T.modelVertex V b = .inr ⟨M.color b, p⟩ ∧ T.modelPoint (M.color b) p = ⟨b, hb, rfl⟩ ∧
        F.profile (M.color b) p = T.modelProfile V b := by
    let c : (LinearExtension.protectedChain hM (M.color b)).Point := ⟨b, hb, rfl⟩
    let p := T.markedPoint (M.color b) c
    have hp := T.modelPoint_markedPoint (M.color b) c
    refine ⟨p, T.modelVertex_protected V _ c, hp, ?_⟩
    have eq : F.profile (M.color b) p = T.modelProfile V (T.modelPoint (M.color b) p).val :=
      T.protected_profile_eq rfl V F W atValue atOrder restored _ _
    rwa [hp] at eq
  cases cl <;> try exact ⟨Or.inl True.intro, Or.inl True.intro⟩
  case b6 src dest =>
    refine ⟨?_, Or.inl trivial⟩
    by_cases hc : M.color x.val = src
    · obtain ⟨b, cb, lt⟩ := hM _ mem x.val hc
      have Q := T.modelVertex_Q V F W atValue atOrder restored forced lt
      rw [xa] at Q
      by_cases pb : chainSpecified J (M.color b)
      · obtain ⟨p, ep, _, fp⟩ := anchored b pb
        rw [ep] at Q
        exact Or.inl (fun _ => ⟨M.color b, p, (congrArg MixedFreeOrbits.Profile.color fp).symm ▸ cb, Q⟩)
      · obtain ⟨o, ho, real⟩ := retained b pb
        rw [T.modelVertex_free V b pb] at Q
        exact Or.inr ⟨o, ho, T.modelProfile V b, real, cb, Q⟩
    · exact Or.inl (fun h => (hc (color.symm.trans h)).elim)
  case b7 src dest =>
    refine ⟨?_, Or.inl trivial⟩
    by_cases hc : M.color x.val = src
    · obtain ⟨b, cb, lt⟩ := hM _ mem x.val hc
      have Q := T.modelVertex_Q V F W atValue atOrder restored forced lt
      rw [xa] at Q
      by_cases pb : chainSpecified J (M.color b)
      · obtain ⟨p, ep, _, fp⟩ := anchored b pb
        rw [ep] at Q
        exact Or.inl (fun _ => ⟨M.color b, p, (congrArg MixedFreeOrbits.Profile.color fp).symm ▸ cb, Q⟩)
      · obtain ⟨o, ho, real⟩ := retained b pb
        rw [T.modelVertex_free V b pb] at Q
        exact Or.inr ⟨o, ho, T.modelProfile V b, real, cb, Q⟩
    · exact Or.inl (fun h => (hc (color.symm.trans h)).elim)
  case b8 src dest =>
    refine ⟨Or.inl trivial, ?_⟩
    by_cases hc : M.color x.val = src
    · obtain ⟨b, cb, inc⟩ := hM _ mem x.val hc
      by_cases pb : chainSpecified J (M.color b)
      · obtain ⟨p, _, mp, fp⟩ := anchored b pb
        refine Or.inl (fun _ => ⟨M.color b, p, (congrArg MixedFreeOrbits.Profile.color fp).symm ▸ cb, ?_⟩)
        rcases E.total inc.1 with lt | lt
        · apply Or.inr
          rw [fx, fp]
          refine ⟨(T.modelProfile_precedence V atValue atOrder restored x.val b).mpr lt, ?_⟩
          change ¬ M.lt x.val (T.modelPoint (M.color b) p).val
          rw [mp]
          exact inc.2.1
        · apply Or.inl
          rw [fx, fp]
          refine ⟨(T.modelProfile_precedence V atValue atOrder restored b x.val).mpr lt, ?_⟩
          change ¬ M.lt (T.modelPoint (M.color b) p).val x.val
          rw [mp]
          exact inc.2.2
      · obtain ⟨o, ho, real⟩ := retained b pb
        exact Or.inr ⟨o, ho, T.modelProfile V b, real, cb, inc.2.1, inc.2.2⟩
    · exact Or.inl (fun h => (hc (color.symm.trans h)).elim)

set_option maxHeartbeats 1800000 in
/-- The model's chosen branch passes the same B1–B10 check used by enumeration. -/
theorem ModelTree.accepts_branch {hM : Models J M} {E : LinearExtension M}
    {D : ModelBranchData hM E} {N : NamedModelBranch D} (T : ModelTree N)
    (regular : DenseProtectedChains J M) : accepts J N.branch = true := by
  let B := N.branch
  let S := ProtectedRectangles.Plan.ofInput J B.rectangle
  let allowed := ProtectedRectangles.filter B.axes S (ProtectedPrunedDomain.admissibleFree J (fun _ => true))
  let tests := ProtectedPrunedDomain.branchTests B.axes B.table S
  let free := ProtectedPrunedDomain.retainedOrbits J B.axes allowed tests
  let forced (p r : Fin J.colors) := S.forced p r = true
  let statics := ProtectedPrunedDomain.globalCheck J B.axes B.table allowed tests = true ∧
    ProtectedRectangles.protectedCheck B.axes S B.table = true ∧ ProtectedPrecedence.protectedCheck S.precedence B.table = true
  obtain ⟨lo, hi, bounds⟩ := T.bounded
  have all := ProtectedTargetRun.isNonemptyWithEntanglement_of_data B.layout B.table B.axes B.base free
    ProtectedPrunedDomain.retainedOrbits_legal J.clauses (fun _ _ => true) forced statics T.states T.data lo hi bounds
    (fun _ => ⟨⟨rfl, fun _ => rfl⟩, fun _ j => Fin.elim0 j⟩) (T.verify_target_plan regular) ?_ ?_
  · obtain ⟨⟨global, rect, prec⟩, run⟩ := all
    exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun i _ => N.allowedShape i),
      Bool.and_eq_true_iff.mpr ⟨N.type_guard,
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨global, rect⟩, prec⟩, run⟩⟩⟩
  · intro q V base atValue atOrder restored
    subst q
    exact ⟨T.verify_cut_projection V atValue atOrder restored, T.verify_order_projection V atValue atOrder restored⟩
  · intro q V base I F C W sorted atValue atOrder restored
    subst q
    have adm := T.protected_profiles_admissible rfl V F W I atValue atOrder restored
    refine ⟨⟨T.global_checks V I F W atValue atOrder restored sorted C,
      ProtectedRectangles.protectedCheck_of_admissible C S adm,
      (ProtectedPrecedence.protectedCheck_iff C sorted S.precedence).mpr (fun i a => (adm i a).1)⟩, ?_⟩
    refine ⟨?_, T.protected_ordered V F W atValue atOrder restored,
      T.entangled_order V F W atValue atOrder restored forced,
      T.included_codes V F W atValue atOrder restored, ?_⟩
    · intro u j
      apply (data_eq_iff atValue atOrder ..).mpr
      rw [restored, restored, T.names, T.names]
    · intro i a e _
      exact T.protected_witnesses V I F W atValue atOrder restored sorted C forced i a _ (List.getElem_mem e.isLt)

theorem generated_complete (J : Decision.ProtectedInput) (sat : Decision.ProtectedSat J) : anyAccepts J = true := by
  obtain ⟨_, _, _, _, N, regular, ⟨enum⟩, listed⟩ := satisfiable_has_named_branch J sat
  obtain ⟨T⟩ := exists_model_tree N enum
  exact List.any_eq_true.mpr ⟨N.branch, listed, T.accepts_branch regular⟩

theorem generated_correct (J : Decision.ProtectedInput) : anyAccepts J = true ↔ Decision.ProtectedSat J :=
  ⟨generated_sound J, generated_complete J⟩

theorem input_complete (input : Decision.Input) (sat : Decision.Sat input) : inputTest input = true := by
  obtain ⟨J, listed, ok⟩ := (ProtectedClauseCompiler.protectedBranches_correct input).mp sat
  exact List.any_eq_true.mpr ⟨J, listed, generated_complete J ok⟩

theorem input_correct (input : Decision.Input) : inputTest input = true ↔ Decision.Sat input :=
  ⟨input_sound input, input_complete input⟩

theorem input_iff_exists_accepted_branch (input : Decision.Input) :
    Decision.Sat input ↔ ∃ J ∈ ProtectedClauseCompiler.protectedBranches input,
      ∃ B ∈ enumerate J.val.colors, accepts J.val B = true := by
  rw [← input_correct]
  simp only [inputTest, anyAccepts, List.any_eq_true]

def protectedSolver : Decision.Solver Decision.ProtectedSat :=
  ⟨anyAccepts, generated_correct⟩

def solver : Decision.Solver Decision.Sat :=
  ⟨inputTest, input_correct⟩

theorem generalDecidability : Decision.GeneralDecidability := ⟨solver⟩

theorem explicitNormalDecidability : Decision.ExplicitNormalDecidability :=
  Decision.explicitNormalDecidability_of_stages BlockCompression.reduction protectedSolver

end FO2PO.ProtectedBranchExtraction

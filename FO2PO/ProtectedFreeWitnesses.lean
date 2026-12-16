import FO2PO.MixedProtectedWitnesses

/-! Witnesses from a protected point to a free orbit. The source descriptor
records the actual source cuts, but the source itself need not be free. -/
namespace FO2PO.ProtectedFreeWitnesses

open ModelPrep TreeQueries Reconstruction NormalForm CutOrbits
open MixedFreeOrbits ProtectedCutPlan MixedProtectedWitnesses
open MixedOrbitPruning (Joint jointCheck jointCheck_iff joint_profiles_iff cutRelation
  TypeCompatible typeCheck typeCheck_iff)

variable {s r m c k : Nat} {axes : Fin m → Axis s r c} {q : Node → Fin s}
  {I : Interpretation axes q} {pc : Fin c → Node}

def axisRelation (anchor j : Fin m) : DenseCutJoint.Relation :=
  if j = anchor then .before else .ordered

def ordered (i : Fin m) (x y : Profile k axes q) : Prop :=
  TypeCompatible x.color y.color x.above x.below y.above y.below ∧
    (∀ j, cutRelation (axisRelation i j) (x.lo j, x.hi j) (y.lo j, y.hi j)) ∧ treeLt x.prec y.prec

private def covers (i : Fin m) (x y : Profile k axes q) : Prop :=
  cutRelation .covers (x.lo i, x.hi i) (y.lo i, y.hi i)

def comparison (axes : Fin m → Axis s r c) (i : Fin m) (o d : FreeOrbit k m c) : Bool :=
  typeCheck o.color d.color o.above o.below d.above d.below &&
    ((List.finRange m).all fun j => jointCheck axes j (axisRelation i j) (o.axisOrbit j) (d.axisOrbit j)) &&
    PrecedenceSlots.mayPrecede o.precSlot d.precSlot

def gap (axes : Fin m → Axis s r c) (i : Fin m) (o d : FreeOrbit k m c) : Bool :=
  jointCheck axes i .covers (o.axisOrbit i) (d.axisOrbit i)

private theorem cutRelation_act_iff (Φ : OrbitAuto I pc) (j : Fin m) (rel : DenseCutJoint.Relation)
    (x y : Profile k axes q) :
    cutRelation rel ((Φ.act x).lo j, (Φ.act x).hi j) ((Φ.act y).lo j, (Φ.act y).hi j) ↔
      cutRelation rel (x.lo j, x.hi j) (y.lo j, y.hi j) := by
  cases rel <;> simp only [cutRelation, MixedOrbitPruning.CutPair.ordered, MixedOrbitPruning.CutPair.overlaps,
    OrbitAuto.act, (Φ.cut j).included]

private theorem ordered_act_iff (Φ : OrbitAuto I pc) (i : Fin m) (x y : Profile k axes q) :
    ordered i (Φ.act x) (Φ.act y) ↔ ordered i x y := by
  unfold ordered
  exact and_congr Iff.rfl (and_congr (forall_congr' fun j =>
    cutRelation_act_iff Φ j (axisRelation i j) x y) (Φ.prec.map_lt x.prec y.prec).symm)

private theorem joint_comparison_iff (sorted : PrecedenceSlots.Sorted pc)
    (i : Fin m) (o d : FreeOrbit k m c) :
    comparison axes i o d = true ↔
      ∃ x y, Realizes I pc x o ∧ Realizes I pc y d ∧ ordered i x y := by
  simp only [comparison, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    jointCheck_iff I, typeCheck_iff]
  have h := joint_profiles_iff I pc sorted o d true (fun j => cutRelation (axisRelation i j))
  simp only [ite_true] at h
  constructor
  · rintro ⟨⟨ht, hc⟩, hp⟩
    obtain ⟨x, y, hx, hy, hc, hp⟩ := h.mp ⟨hc, hp⟩
    exact ⟨x, y, hx, hy, by simpa only [hx.color, hy.color, hx.above, hx.below, hy.above, hy.below] using ht,
      hc, hp⟩
  · rintro ⟨x, y, hx, hy, ht, hc, hp⟩
    obtain ⟨hc, hp⟩ := h.mpr ⟨x, y, hx, hy, hc, hp⟩
    exact ⟨⟨by simpa only [hx.color, hy.color, hx.above, hx.below, hy.above, hy.below] using ht, hc⟩, hp⟩

private theorem comparison_from_iff (sorted : PrecedenceSlots.Sorted pc)
    (i : Fin m) {x : Profile k axes q} {o : FreeOrbit k m c} (hx : Realizes I pc x o)
    (d : FreeOrbit k m c) :
    comparison axes i o d = true ↔ ∃ y, Realizes I pc y d ∧ ordered i x y := by
  rw [joint_comparison_iff (I := I) sorted]
  constructor
  · rintro ⟨x', y, hx', hy, h⟩
    obtain ⟨Φ, eq⟩ := exists_orbitAuto I pc sorted hx' hx
    exact ⟨Φ.act y, Φ.realizes hy, by simpa only [eq] using (ordered_act_iff Φ i x' y).mpr h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨x, y, hx, hy, h⟩

private theorem comparison_to_iff (sorted : PrecedenceSlots.Sorted pc)
    (i : Fin m) {x : Profile k axes q} {o : FreeOrbit k m c} (hx : Realizes I pc x o)
    (d : FreeOrbit k m c) :
    comparison axes i d o = true ↔ ∃ y, Realizes I pc y d ∧ ordered i y x := by
  rw [joint_comparison_iff (I := I) sorted]
  constructor
  · rintro ⟨y, x', hy, hx', h⟩
    obtain ⟨Φ, eq⟩ := exists_orbitAuto I pc sorted hx' hx
    exact ⟨Φ.act y, Φ.realizes hy, by simpa only [eq] using (ordered_act_iff Φ i y x').mpr h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y, x, hy, hx, h⟩

private theorem joint_gap_iff (sorted : PrecedenceSlots.Sorted pc)
    (i : Fin m) {x : Profile k axes q} {o d : FreeOrbit k m c} (hx : Realizes I pc x o)
    (occupied : ∃ y, Realizes I pc y d) :
    gap axes i o d = true ↔ ∃ y, Realizes I pc y d ∧ covers i x y := by
  rw [gap, jointCheck_iff I]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := occupied
    let R (j : Fin m) (a b : MixedOrbitPruning.CutPair (axes := axes) (q := q) j) :=
      if j = i then cutRelation .covers a b else True
    have hj (j : Fin m) : Joint I j (R j) (o.axisOrbit j) (d.axisOrbit j) := by
      by_cases eq : j = i
      · subst j
        simpa only [R, eq_self, ite_true] using h
      · exact ⟨(x.lo j, x.hi j), (y.lo j, y.hi j), hx.cells j, hy.cells j, by simp [R, eq]⟩
    obtain ⟨x', y', hx', hy', hr, _⟩ :=
      (joint_profiles_iff I pc sorted o d false R).mp ⟨hj, trivial⟩
    obtain ⟨Φ, eq⟩ := exists_orbitAuto I pc sorted hx' hx
    have hg : covers i x' y' := by simpa only [R, eq_self, ite_true, covers] using hr i
    refine ⟨Φ.act y', Φ.realizes hy', ?_⟩
    have ha := (cutRelation_act_iff Φ i .covers x' y').mpr hg
    simpa only [eq, covers] using ha
  · rintro ⟨y, hy, h⟩
    exact ⟨(x.lo i, x.hi i), (y.lo i, y.hi i), hx.cells i, hy.cells i, h⟩

theorem ordered_iff_Q (F : Family k axes q) (forced : Fin k → Fin k → Prop)
    (i : Fin m) (a b : Vertex k axes q)
    (ha : (F.data forced).anchor a = some i ∧ (F.data forced).anchor b = none ∨
      (F.data forced).anchor a = none ∧ (F.data forced).anchor b = some i) :
    ordered i (F.view a) (F.view b) ↔ (F.data forced).Q a b := by
  let B := F.data forced
  have anchor : B.W a b ↔ Included (B.hi a i) (B.lo b i) := by
    constructor
    · intro h
      rcases ha with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact h.1 i ha
      · exact h.2 i hb
    · intro h
      have test (x : Vertex k axes q) (hx : B.anchor x = some i ∨ B.anchor x = none)
          (j : Fin m) (hj : B.anchor x = some j) : j = i := by
        rcases hx with eq | eq
        · exact Option.some.inj (hj.symm.trans eq)
        · rw [eq] at hj
          cases hj
      rcases ha with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨fun j hj => test a (Or.inl ha) j hj ▸ h, fun j hj => test b (Or.inr hb) j hj ▸ h⟩
      · exact ⟨fun j hj => test a (Or.inr ha) j hj ▸ h, fun j hj => test b (Or.inl hb) j hj ▸ h⟩
  have cuts : (∀ j, cutRelation (axisRelation i j)
      ((F.view a).lo j, (F.view a).hi j) ((F.view b).lo j, (F.view b).hi j)) ↔
      B.M a b ∧ Included (B.hi a i) (B.lo b i) := by
    constructor
    · intro h
      have hAnchor : Included (B.hi a i) (B.lo b i) := by
        simpa only [axisRelation, eq_self, ite_true, cutRelation, B, Family.data] using h i
      refine ⟨fun j => ?_, hAnchor⟩
      by_cases eq : j = i
      · subst j
        exact ⟨fun {_} h => hAnchor ((F.view a).ordered i h),
          fun {_} h => (F.view b).ordered i (hAnchor h)⟩
      · simpa only [axisRelation, ite_eq_right eq, cutRelation, MixedOrbitPruning.CutPair.ordered, B, Family.data] using h j
    · rintro ⟨hm, hw⟩ j
      by_cases eq : j = i
      · subst j
        simpa only [axisRelation, eq_self, ite_true, cutRelation, B, Family.data] using hw
      · simpa only [axisRelation, ite_eq_right eq, cutRelation, MixedOrbitPruning.CutPair.ordered, B, Family.data] using hm j
  have ht : TypeCompatible (F.view a).color (F.view b).color
      (F.view a).above (F.view a).below (F.view b).above (F.view b).below ↔ B.P a b := Iff.rfl
  rw [ordered, ht, cuts, ← anchor]
  exact ⟨fun ⟨hp, ⟨hm, hw⟩, ht⟩ => ⟨hp, hm, hw, ht⟩,
    fun ⟨hp, hm, hw, ht⟩ => ⟨hp, ⟨hm, hw⟩, ht⟩⟩

private theorem covers_iff_gap (F : Family k axes q) (i : Fin m) (a : Point axes q i)
    (y : Profile k axes q) :
    covers i (F.profile i a) y ↔ ¬ (y.lo i).val a ∧ (y.hi i).val a := by
  change (Included (y.lo i).val ((F.profile i a).lo i).val ∧
    Included ((F.profile i a).hi i).val (y.hi i).val) ↔ _
  rw [F.before, F.through]
  constructor
  · exact fun ⟨lo, hi⟩ => ⟨fun h => treeLt_irrefl _ (lo h), hi (Or.inl rfl)⟩
  · rintro ⟨lo, hi⟩
    constructor
    · intro b hb
      rcases treeLt_total b.val a.val with eq | lt | gt
      · exact (lo ((Subtype.ext eq : b = a) ▸ hb)).elim
      · exact lt
      · exact (lo ((y.lo i).property gt hb)).elim
    · intro b hb
      rcases hb with rfl | lt
      · exact hi
      · exact (y.hi i).property lt hi

/-- B8 depends only on the pair of cuts at the marked anchor. -/
theorem anchorGap_iff (sorted : PrecedenceSlots.Sorted pc) (F : Family k axes q)
    (i : Fin m) (a : Point axes q i) (anchor : PairOrbit c)
    (hc : I.cell i anchor ((F.profile i a).lo i) ((F.profile i a).hi i))
    (d : FreeOrbit k m c) (occupied : ∃ y, Realizes I pc y d) :
    jointCheck axes i .covers anchor (d.axisOrbit i) = true ↔
      ∃ y, Realizes I pc y d ∧ ¬ (y.lo i).val a ∧ (y.hi i).val a := by
  obtain ⟨o, _, ho⟩ := profile_covered I pc sorted (F.profile i a)
  rw [I.cell_unique i hc (ho.cells i)]
  exact (joint_gap_iff sorted i ho occupied).trans
    (exists_congr fun _ => and_congr Iff.rfl (covers_iff_gap F i a _))

/-- Read one clause at a protected source with a certified orbit descriptor. -/
def test (axes : Fin m → Axis s r c) (i : Fin m) (o : FreeOrbit k m c) (cl : Clause k)
    (d : FreeOrbit k m c) : Bool :=
  match cl with
  | .b6 _ ts => ts.contains d.color && comparison axes i o d
  | .b7 _ ts => ts.contains d.color && comparison axes i d o
  | .b8 _ ts => ts.contains d.color && gap axes i o d
  | _ => false

/-- Directed witnesses use the reconstruction relation. An incomparable
witness uses the sufficient anchor gap from the model encoding. -/
def Target (F : Family k axes q) (forced : Fin k → Fin k → Prop)
    (i : Fin m) (a : Point axes q i) (cl : Clause k) (y : Profile k axes q) : Prop :=
  match cl with
  | .b6 _ ts => y.color ∈ ts ∧ (F.data forced).Q (.inr ⟨i, a⟩) (.inl y)
  | .b7 _ ts => y.color ∈ ts ∧ (F.data forced).Q (.inl y) (.inr ⟨i, a⟩)
  | .b8 _ ts => y.color ∈ ts ∧ ¬ (y.lo i).val a ∧ (y.hi i).val a
  | _ => False

theorem test_iff (sorted : PrecedenceSlots.Sorted pc) (F : Family k axes q)
    (forced : Fin k → Fin k → Prop) (i : Fin m) (a : Point axes q i)
    {o d : FreeOrbit k m c} (h : Realizes I pc (F.profile i a) o)
    (occupied : ∃ y, Realizes I pc y d) (cl : Clause k) :
    test axes i o cl d = true ↔ ∃ y, Realizes I pc y d ∧ Target F forced i a cl y := by
  have unpack (ts : List (Fin k)) (P : Profile k axes q → Prop) :
      (d.color ∈ ts ∧ ∃ y, Realizes I pc y d ∧ P y) ↔
        ∃ y, Realizes I pc y d ∧ y.color ∈ ts ∧ P y := by
    exact ⟨fun ⟨hc, y, hy, hp⟩ => ⟨y, hy, hy.color ▸ hc, hp⟩,
      fun ⟨y, hy, hc, hp⟩ => ⟨hy.color ▸ hc, y, hy, hp⟩⟩
  have up (y : Profile k axes q) : ordered i (F.profile i a) y ↔
      (F.data forced).Q (.inr ⟨i, a⟩) (.inl y) :=
    ordered_iff_Q F forced i (.inr ⟨i, a⟩) (.inl y) (Or.inl ⟨rfl, rfl⟩)
  have down (y : Profile k axes q) : ordered i y (F.profile i a) ↔
      (F.data forced).Q (.inl y) (.inr ⟨i, a⟩) :=
    ordered_iff_Q F forced i (.inl y) (.inr ⟨i, a⟩) (Or.inr ⟨rfl, rfl⟩)
  cases cl <;> simp only [test, Target, Bool.and_eq_true, List.contains_iff_mem, Bool.false_eq_true,
    and_false, exists_false, comparison_from_iff sorted i h, comparison_to_iff sorted i h,
    joint_gap_iff sorted i h occupied, unpack, up, down, covers_iff_gap]

end FO2PO.ProtectedFreeWitnesses

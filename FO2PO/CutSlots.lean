import FO2PO.CutIntervalExtrema

/-! Exact cuts and extrema relative to a finite paired list of named cuts. -/
namespace FO2PO.CutSlots

open CutOrbits OrbitPairs TreeQueries FreeOrbitBounds FreeOrbitProjections CutIntervalExtrema

/-- The endpoints are named, and naming either cut at a point also names
its adjacent mate. -/
structure Paired {c : Nat} (cs : Fin c → TreeCut) : Prop where
  empty_named : ∃ j, cs j = TreeCut.empty
  full_named : ∃ j, cs j = TreeCut.full
  before_named : ∀ p, (∃ j, cs j = TreeCut.through p) → ∃ j, cs j = TreeCut.before p
  through_named : ∀ p, (∃ j, cs j = TreeCut.before p) → ∃ j, cs j = TreeCut.through p

def lower {c : Nat} (cs : Fin c → TreeCut) (s : Fin (2 * c + 1)) : TreeCut :=
  (PrecedenceSlots.lowerIndex s).elim TreeCut.empty cs

def upper {c : Nat} (cs : Fin c → TreeCut) (s : Fin (2 * c + 1)) : TreeCut :=
  (PrecedenceSlots.upperIndex s).elim TreeCut.full cs

private theorem sorted_le {c : Nat} {cs : Fin c → TreeCut} (hs : StrictSorted cs)
    {a b : Fin c} (h : a.val ≤ b.val) : treeCutOrder.le (cs a) (cs b) := by
  rcases Nat.eq_or_lt_of_le h with he | hl
  · exact Or.inl (congrArg cs (Fin.ext he))
  · exact Or.inr (hs a b hl)

private theorem le_lower {c : Nat} {cs : Fin c → TreeCut} (hs : StrictSorted cs)
    (s : Fin (2 * c + 1)) (i : Fin c) (hi : i.val < s.val / 2) :
    treeCutOrder.le (cs i) (lower cs s) := by
  have hp : 0 < s.val / 2 := by omega
  have hb : s.val / 2 - 1 < c := by have := s.isLt; omega
  simpa only [lower, PrecedenceSlots.lowerIndex, hp, dite_true, Option.elim_some] using
    sorted_le hs (a := i) (b := ⟨s.val / 2 - 1, hb⟩) (by dsimp; omega)

private theorem upper_le {c : Nat} {cs : Fin c → TreeCut} (hs : StrictSorted cs)
    (s : Fin (2 * c + 1)) (i : Fin c) (hi : s.val / 2 ≤ i.val) :
    treeCutOrder.le (upper cs s) (cs i) := by
  have hb := Nat.lt_of_le_of_lt hi i.isLt
  simpa only [upper, PrecedenceSlots.upperIndex, hb, dite_true, Option.elim_some] using
    sorted_le hs (a := ⟨s.val / 2, hb⟩) (b := i) hi

private theorem outside {c : Nat} {cs : Fin c → TreeCut} (hs : StrictSorted cs)
    (s : Fin (2 * c + 1)) (i : Fin c) :
    treeCutOrder.le (cs i) (lower cs s) ∨ treeCutOrder.le (upper cs s) (cs i) := by
  by_cases hi : i.val < s.val / 2
  · exact Or.inl (le_lower hs s i hi)
  · exact Or.inr (upper_le hs s i (Nat.le_of_not_gt hi))

theorem even_position_iff {c : Nat} (cs : Fin c → TreeCut) (hs : StrictSorted cs)
    (A : TreeCut) (s : Fin (2 * c + 1)) (even : s.val % 2 = 0) :
    (cutSlotOf cs A).slot = s ↔
      (∀ i, i.val < s.val / 2 → treeCutOrder.lt (cs i) A) ∧
      (∀ i, s.val / 2 ≤ i.val → treeCutOrder.lt A (cs i)) := by
  classical
  let below (i : Fin c) := decide (treeCutOrder.lt (cs i) A)
  let n := ((List.finRange c).filter below).length
  let named := (List.finRange c).any fun i => decide (cs i = A)
  have hn : n ≤ c := by
    simpa [n] using (List.length_filter_le (p := below) (l := List.finRange c))
  have before (i : Fin c) : treeCutOrder.lt (cs i) A ↔ i.val < n := by
    have init := filter_finRange_downward c below (by
      intro a b hab hb
      exact decide_eq_true (treeCutOrder.trans (hs a b hab) (of_decide_eq_true hb))) i
    simpa [below, n] using init
  have value : (cutSlotOf cs A).slot.val = 2 * n + (if named then 1 else 0) := by
    dsimp only [cutSlotOf]
    change (if h : named = true then (⟨2 * n + 1, _⟩ : Fin (2 * c + 1))
      else ⟨2 * n, _⟩).val = _
    split <;> simp_all
  have named_iff : named = true ↔ ∃ i, cs i = A := by
    simp only [named, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · intro he
    have hv : s.val = _ := he ▸ value
    have hno : named = false := by
      cases h : named
      · rfl
      · simp only [h, ite_true] at hv
        omega
    rw [hno] at hv
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hv
    refine ⟨fun i hi => (before i).mpr (by omega), ?_⟩
    intro i hi
    rcases treeCutOrder.total (cs i) A with he | hl | hr
    · have hEq := named_iff.mpr ⟨i, he⟩
      rw [hno] at hEq
      cases hEq
    · have hnlt := (before i).mp hl
      omega
    · exact hr
  · rintro ⟨hl, hr⟩
    have hno : ¬ named = true := by
      intro h
      obtain ⟨i, hi⟩ := named_iff.mp h
      by_cases hi' : i.val < s.val / 2
      · exact treeCutOrder.irrefl _ (hi ▸ hl i hi')
      · exact treeCutOrder.irrefl _ (hi ▸ hr i (Nat.le_of_not_gt hi'))
    have hd : n = s.val / 2 := by
      rcases Nat.lt_trichotomy n (s.val / 2) with h | he | h
      · let j : Fin c := ⟨n, by have := s.isLt; omega⟩
        have hj : n < n := (before j).mp (hl j h)
        omega
      · exact he
      · let j : Fin c := ⟨s.val / 2, Nat.lt_of_lt_of_le h hn⟩
        exact (treeCutOrder.irrefl _ (treeCutOrder.trans (hr j (Nat.le_refl _)) ((before j).mpr h))).elim
    apply Fin.ext
    simp [hno] at value
    omega

/-- Even positions are the open intervals between successive named cuts.
The exterior positions are empty when both endpoints are named. -/
theorem open_position_iff {c : Nat} (cs : Fin c → TreeCut) (hs : StrictSorted cs)
    (paired : Paired cs) (A : TreeCut) (s : Fin (2 * c + 1)) (even : s.val % 2 = 0) :
    (cutSlotOf cs A).slot = s ↔ treeCutOrder.lt (lower cs s) A ∧ treeCutOrder.lt A (upper cs s) := by
  rw [even_position_iff cs hs A s even]
  constructor
  · rintro ⟨hl, hu⟩
    constructor
    · by_cases h : 0 < s.val / 2
      · simp only [lower, PrecedenceSlots.lowerIndex, h, dite_true, Option.elim_some]
        exact hl ⟨s.val / 2 - 1, by have := s.isLt; omega⟩ (by dsimp; omega)
      · obtain ⟨i, hi⟩ := paired.empty_named
        have hh := hu i (by omega)
        rw [hi] at hh
        exact False.elim (treeCutOrder.irrefl _ (treeCutOrder.lt_of_lt_le hh (treeCut_empty_le A)))
    · by_cases h : s.val / 2 < c
      · simpa only [upper, PrecedenceSlots.upperIndex, h, dite_true, Option.elim_some] using
          hu ⟨s.val / 2, h⟩ (Nat.le_refl _)
      · obtain ⟨i, hi⟩ := paired.full_named
        have hh := hl i (by have := i.isLt; omega)
        rw [hi] at hh
        exact False.elim (treeCutOrder.irrefl _ (treeCutOrder.lt_of_lt_le hh (treeCut_le_full A)))
  · rintro ⟨hl, hr⟩
    exact ⟨fun i hi => treeCutOrder.lt_of_le_lt (le_lower hs s i hi) hl,
      fun i hi => treeCutOrder.lt_of_lt_le hr (upper_le hs s i hi)⟩

private theorem unnamed_of_inside {c : Nat} {cs : Fin c → TreeCut} (hs : StrictSorted cs)
    {s : Fin (2 * c + 1)} {A : TreeCut}
    (h : treeCutOrder.lt (lower cs s) A ∧ treeCutOrder.lt A (upper cs s)) :
    ∀ j, A ≠ cs j := by
  intro j he
  rw [he] at h
  rcases outside hs s j with hj | hj
  · exact treeCutOrder.irrefl _ (treeCutOrder.lt_of_lt_le h.1 hj)
  · exact treeCutOrder.irrefl _ (treeCutOrder.lt_of_lt_le h.2 hj)

private theorem unnamed_flags {c : Nat} {cs : Fin c → TreeCut} (paired : Paired cs)
    (A : TreeCut) (hne : ∀ j, A ≠ cs j) :
    (cutSlotOf cs A).adjBelow = false ∧ (cutSlotOf cs A).adjAbove = false := by
  classical
  constructor
  · unfold cutSlotOf
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
    obtain ⟨p, hl, hu⟩ := treeCut_adjacent_iff.mp (of_decide_eq_true hi)
    obtain ⟨j, hj⟩ := paired.through_named p ⟨i, hl⟩
    exact hne j (hu.trans hj.symm)
  · unfold cutSlotOf
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
    obtain ⟨p, hl, hu⟩ := treeCut_adjacent_iff.mp (of_decide_eq_true hi)
    obtain ⟨j, hj⟩ := paired.before_named p ⟨i, hu⟩
    exact hne j (hl.trans hj.symm)

/-- An open position fixes the kind of its cut. Its adjacency flags
are both false because the named cuts are closed under taking mates. -/
theorem open_slot_iff {c : Nat} (cs : Fin c → TreeCut) (hs : StrictSorted cs)
    (paired : Paired cs) (A : TreeCut) (S : CutSlot c) (even : S.slot.val % 2 = 0) :
    cutSlotOf cs A = S ↔
      (treeCutOrder.lt (lower cs S.slot) A ∧ treeCutOrder.lt A (upper cs S.slot)) ∧
        S.kind.matches A ∧ S.adjBelow = false ∧ S.adjAbove = false := by
  have hp := open_position_iff cs hs paired A S.slot even
  constructor
  · intro h
    have inside := hp.mp (congrArg CutSlot.slot h)
    have flags := unnamed_flags paired A (unnamed_of_inside hs inside)
    rw [h] at flags
    exact ⟨inside, cutKindOf_eq_iff.mp (congrArg CutSlot.kind h), flags⟩
  · rintro ⟨inside, hk, hb, ha⟩
    have hslot := hp.mpr inside
    have hkind := cutKindOf_eq_iff.mpr hk
    have flags := unnamed_flags paired A (unnamed_of_inside hs inside)
    have hbelow := flags.1.trans hb.symm
    have habove := flags.2.trans ha.symm
    have ext {X Y : CutSlot c} (hs : X.slot = Y.slot) (hk : X.kind = Y.kind)
        (hb : X.adjBelow = Y.adjBelow) (ha : X.adjAbove = Y.adjAbove) : X = Y := by
      cases X
      cases Y
      cases hs
      cases hk
      cases hb
      cases ha
      rfl
    exact ext hslot hkind hbelow habove

private theorem lower_named_or_empty {c : Nat} (cs : Fin c → TreeCut) (s : Fin (2 * c + 1)) :
    lower cs s = TreeCut.empty ∨ ∃ j, lower cs s = cs j := by
  unfold lower
  cases PrecedenceSlots.lowerIndex s with
  | none => exact Or.inl rfl
  | some j => exact Or.inr ⟨j, rfl⟩

private theorem upper_named_or_full {c : Nat} (cs : Fin c → TreeCut) (s : Fin (2 * c + 1)) :
    upper cs s = TreeCut.full ∨ ∃ j, upper cs s = cs j := by
  unfold upper
  cases PrecedenceSlots.upperIndex s with
  | none => exact Or.inl rfl
  | some j => exact Or.inr ⟨j, rfl⟩

theorem open_endpoints {c : Nat} {cs : Fin c → TreeCut} (hs : StrictSorted cs)
    (paired : Paired cs) {s : Fin (2 * c + 1)}
    (between : treeCutOrder.Between (lower cs s) (upper cs s)) :
    (∀ p, lower cs s ≠ TreeCut.before p) ∧ (∀ p, upper cs s ≠ TreeCut.through p) := by
  obtain ⟨A, hLA, hAU⟩ := between
  constructor
  · intro p he
    rcases lower_named_or_empty cs s with hempty | ⟨i, hi⟩
    · exact treeCut_before_ne_empty p (he.symm.trans hempty)
    obtain ⟨j, hj⟩ := paired.through_named p ⟨i, hi.symm.trans he⟩
    rcases outside hs s j with below | above
    · rw [hj, he] at below
      exact treeCutOrder.irrefl _ (treeCutOrder.lt_of_lt_le (treeCut_before_lt_through p) below)
    · have hab := treeCutOrder.lt_of_lt_le hAU above
      rw [he] at hLA
      rw [hj] at hab
      exact (treeCut_adjacent_iff.mpr ⟨p, rfl, rfl⟩).2 ⟨A, hLA, hab⟩
  · intro p he
    rcases upper_named_or_full cs s with hfull | ⟨i, hi⟩
    · exact treeCut_through_ne_full p (he.symm.trans hfull)
    obtain ⟨j, hj⟩ := paired.before_named p ⟨i, hi.symm.trans he⟩
    rcases outside hs s j with below | above
    · have habl := treeCutOrder.lt_of_le_lt below hLA
      rw [hj] at habl
      rw [he] at hAU
      exact (treeCut_adjacent_iff.mpr ⟨p, rfl, rfl⟩).2 ⟨A, habl, hAU⟩
    · rw [hj, he] at above
      exact treeCutOrder.irrefl _ (treeCutOrder.lt_of_lt_le (treeCut_before_lt_through p) above)

theorem open_realizable_iff {c : Nat} (cs : Fin c → TreeCut) (hs : StrictSorted cs)
    (paired : Paired cs) (S : CutSlot c) (even : S.slot.val % 2 = 0) :
    (∃ A, cutSlotOf cs A = S) ↔
    treeCutOrder.Between (lower cs S.slot) (upper cs S.slot) ∧
      S.kind ≠ .empty ∧ S.kind ≠ .full ∧ S.adjBelow = false ∧ S.adjAbove = false := by
  constructor
  · rintro ⟨A, hA⟩
    obtain ⟨⟨hl, hu⟩, hk, hb, ha⟩ := (open_slot_iff cs hs paired A S even).mp hA
    refine ⟨⟨A, hl, hu⟩, ?_, ?_, hb, ha⟩
    · intro he
      rw [he] at hk
      change A = TreeCut.empty at hk
      rw [hk] at hl
      exact treeCutOrder.irrefl _ (treeCutOrder.lt_of_le_lt (treeCut_empty_le _) hl)
    · intro he
      rw [he] at hk
      change A = TreeCut.full at hk
      rw [hk] at hu
      exact treeCutOrder.irrefl _ (treeCutOrder.lt_of_lt_le hu (treeCut_le_full _))
  · rintro ⟨hbetween, hne, hnf, hb, ha⟩
    obtain ⟨A, hl, hu, hk⟩ := interior_kind hbetween S.kind hne hnf
    exact ⟨A, (open_slot_iff cs hs paired A S even).mpr ⟨⟨hl, hu⟩, hk, hb, ha⟩⟩

/-- Decode the bound and its attainment directly from the slot index. -/
def summary {c : Nat} (cs : Fin c → TreeCut) (S : CutSlot c) (up : Bool) : Summary TreeCut :=
  match namedIndex S with
  | some j => ⟨cs j, true⟩
  | none => ⟨if up then upper cs S.slot else lower cs S.slot, false⟩

theorem exactSummary {c : Nat} (cs : Fin c → TreeCut) (hs : StrictSorted cs)
    (paired : Paired cs) (S : CutSlot c) (occupied : ∃ A, cutSlotOf cs A = S) (up : Bool) :
    ExactBound (direction up) (fun A => cutSlotOf cs A = S) (summary cs S up) := by
  by_cases odd : S.slot.val % 2 = 1
  · let j : Fin c := ⟨S.slot.val / 2, by have := S.slot.isLt; omega⟩
    have index : namedIndex S = some j := by simp [namedIndex, odd, j]
    simpa only [summary, index] using
      exactNamed cs hs S j (by dsimp [j]; omega) occupied up
  · have even : S.slot.val % 2 = 0 := by omega
    obtain ⟨hbetween, hne, hnf, hb, ha⟩ := (open_realizable_iff cs hs paired S even).mp occupied
    obtain ⟨hL, hU⟩ := open_endpoints hs paired hbetween
    have hLU : treeCutOrder.lt (lower cs S.slot) (upper cs S.slot) := by
      obtain ⟨_, hl, hu⟩ := hbetween
      exact treeCutOrder.trans hl hu
    have cell : (fun A => cutSlotOf cs A = S) =
        (fun A => treeCutOrder.lt (lower cs S.slot) A ∧ treeCutOrder.lt A (upper cs S.slot) ∧
          S.kind.matches A) := by
      funext A
      apply propext
      rw [open_slot_iff cs hs paired A S even]
      simp only [hb, ha, and_true, and_assoc]
    rw [cell]
    simpa only [summary, namedIndex, odd, dite_false] using
      exact_interval hLU hL hU S.kind hne hnf up

/-- Exact extrema for every coordinate, computed from an occupied orbit descriptor. -/
def orbitExtrema {k q c : Nat} (K : AxisConstants q c)
    (paired : ∀ i, Paired (K.axisConsts i)) (o : FreeOrbit k q c)
    (occupied : ∃ x, freeOrbitOf K x = o) (up : Bool) : Extrema K o up where
  prec := (PrecedenceSlots.summaryCode o.precSlot up).map (PrecedenceSlots.CutRef.eval K.precConsts)
  lo i := summary (K.axisConsts i) (o.axisOrbit i).loSlot up
  hi i := summary (K.axisConsts i) (o.axisOrbit i).hiSlot up
  precExact := PrecedenceSlots.exactProjection K o occupied up
  loExact i := by
    rw [funext fun A => propext (lo_projection_iff K o occupied i A)]
    obtain ⟨x, hx⟩ := occupied
    exact exactSummary _ (K.axisSorted i) (paired i) _
      ⟨x.lo i, congrArg (fun d => (d.axisOrbit i).loSlot) hx⟩ up
  hiExact i := by
    rw [funext fun A => propext (hi_projection_iff K o occupied i A)]
    obtain ⟨x, hx⟩ := occupied
    exact exactSummary _ (K.axisSorted i) (paired i) _
      ⟨x.hi i, congrArg (fun d => (d.axisOrbit i).hiSlot) hx⟩ up

/-- Different numerical positions impose the corresponding strict order
on every pair of representatives. -/
theorem lt_of_position_lt {c : Nat} {cs : Fin c → TreeCut} (hs : StrictSorted cs)
    {A B : TreeCut} (h : (cutSlotOf cs A).slot.val < (cutSlotOf cs B).slot.val) :
    treeCutOrder.lt A B := by
  have relative (X : TreeCut) (j : Fin c) :
      (2 * j.val + 1 < (cutSlotOf cs X).slot.val → treeCutOrder.lt (cs j) X) ∧
      ((cutSlotOf cs X).slot.val < 2 * j.val + 1 → treeCutOrder.lt X (cs j)) ∧
      ((cutSlotOf cs X).slot.val = 2 * j.val + 1 → X = cs j) := by
    let s := (cutSlotOf cs X).slot
    suffices H :
        (2 * j.val + 1 < s.val → treeCutOrder.lt (cs j) X) ∧
        (s.val < 2 * j.val + 1 → treeCutOrder.lt X (cs j)) by
      exact ⟨H.1, H.2, (named_slot_iff cs hs X j).mp⟩
    by_cases he : s.val % 2 = 0
    · obtain ⟨hl, hr⟩ := (even_position_iff cs hs X s he).mp rfl
      exact ⟨fun h => hl j (by omega), fun h => hr j (by omega)⟩
    · let i : Fin c := ⟨s.val / 2, by have := s.isLt; omega⟩
      have hi : s.val = 2 * i.val + 1 := by dsimp [i]; omega
      have hX := (named_slot_iff cs hs X i).mp hi
      constructor
      · intro h
        rw [hX]
        apply hs
        change 2 * j.val + 1 < s.val at h
        omega
      · intro h
        rw [hX]
        apply hs
        change s.val < 2 * j.val + 1 at h
        omega
  let a := (cutSlotOf cs A).slot.val
  let b := (cutSlotOf cs B).slot.val
  change a < b at h
  let j : Fin c := ⟨a / 2, by have := (cutSlotOf cs B).slot.isLt; change b < 2 * c + 1 at this; omega⟩
  have hj : 2 * j.val + 1 = 2 * (a / 2) + 1 := rfl
  have hA : treeCutOrder.le A (cs j) := by
    rcases Nat.lt_or_ge a (2 * j.val + 1) with ha | ha
    · exact Or.inr ((relative A j).2.1 ha)
    · exact Or.inl ((relative A j).2.2 (by change a = _; omega))
  have hB : treeCutOrder.le (cs j) B := by
    rcases Nat.lt_or_ge (2 * j.val + 1) b with hb | hb
    · exact Or.inr ((relative B j).1 hb)
    · exact Or.inl (((relative B j).2.2 (by change b = _; omega)).symm)
  by_cases he : a < 2 * j.val + 1
  · exact treeCutOrder.lt_of_lt_le ((relative A j).2.1 he) hB
  · exact treeCutOrder.lt_of_le_lt hA ((relative B j).1 (by change _ < b; omega))

end FO2PO.CutSlots

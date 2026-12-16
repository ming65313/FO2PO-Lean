import FO2PO.CutSlots
import FO2PO.FreeOrbitEnumeration

/-! Finite realizability tests for cut slots and ordered cut pairs. -/
namespace FO2PO.CutPairCheck

open CutOrbits OrbitPairs CutSlots CutIntervalExtrema FreeOrbitProjections

/-- The finite data used by the tests. The entry `adjacent i j` is directed. -/
structure Table (c : Nat) where
  kind : Fin c → CutKind
  adjacent : Fin c → Fin c → Bool

structure Table.Represents {c : Nat} (T : Table c) (cs : Fin c → TreeCut) : Prop where
  kind_eq : ∀ j, T.kind j = cutKindOf (cs j)
  adjacent_iff : ∀ i j,
    T.adjacent i j = true ↔ treeCutOrder.Gap .adjacent (cs i) (cs j)


/-- In a sorted paired list, adjacency is determined by consecutive
indices and the two kinds at those indices. -/
def Table.fromKinds {c : Nat} (kind : Fin c → CutKind) : Table c where
  kind := kind
  adjacent i j := decide (i.val + 1 = j.val ∧ kind i = .beforePoint ∧ kind j = .throughPoint)

private theorem adjacent_indices {c : Nat} {cs : Fin c → TreeCut} (hs : StrictSorted cs)
    {i j : Fin c} (h : treeCutOrder.Gap .adjacent (cs i) (cs j)) :
    i.val + 1 = j.val := by
  have hij : i.val < j.val := by
    rcases Nat.lt_trichotomy i.val j.val with hl | he | hr
    · exact hl
    · have heq : i = j := Fin.ext he
      subst j
      exact (treeCutOrder.irrefl _ h.1).elim
    · exact (treeCutOrder.irrefl _ (treeCutOrder.trans h.1 (hs j i hr))).elim
  by_cases he : i.val + 1 = j.val
  · exact he
  · let m : Fin c := ⟨i.val + 1, by have := j.isLt; omega⟩
    exact (h.2 ⟨cs m, hs i m (by dsimp [m]; omega), hs m j (by dsimp [m]; omega)⟩).elim

theorem Table.fromKinds_represents {c : Nat} {cs : Fin c → TreeCut}
    (hs : StrictSorted cs) (paired : Paired cs) (kind : Fin c → CutKind)
    (hk : ∀ i, kind i = cutKindOf (cs i)) : (Table.fromKinds kind).Represents cs := by
  refine ⟨hk, ?_⟩
  intro i j
  simp only [Table.fromKinds, decide_eq_true_eq, hk]
  constructor
  · rintro ⟨hij, hi, _⟩
    obtain ⟨p, hp⟩ := cutKindOf_eq_iff.mp hi
    obtain ⟨l, hl⟩ := paired.through_named p ⟨i, hp⟩
    have hadj := treeCut_adjacent_iff.mpr ⟨p, hp, hl⟩
    have hlj : l = j := Fin.ext ((adjacent_indices hs hadj).symm.trans hij)
    exact hlj ▸ hadj
  · intro h
    obtain ⟨p, hi, hj⟩ := treeCut_adjacent_iff.mp h
    exact ⟨adjacent_indices hs h, cutKindOf_eq_iff.mpr ⟨p, hi⟩,
      cutKindOf_eq_iff.mpr ⟨p, hj⟩⟩

/-- The descriptor of the named cut at index `j`. -/
def Table.namedSlot {c : Nat} (T : Table c) (j : Fin c) : CutSlot c :=
  ⟨⟨2 * j.val + 1, by have := j.isLt; omega⟩, T.kind j,
    (List.finRange c).any (fun i => T.adjacent i j),
    (List.finRange c).any (fun i => T.adjacent j i)⟩

theorem namedSlot_correct {c : Nat} {T : Table c} {cs : Fin c → TreeCut}
    (hT : T.Represents cs) (hs : StrictSorted cs) (j : Fin c) :
    T.namedSlot j = cutSlotOf cs (cs j) := by
  classical
  have ht (i j : Fin c) : T.adjacent i j =
      decide (treeCutOrder.Gap .adjacent (cs i) (cs j)) :=
    Bool.eq_iff_iff.mpr ((hT.adjacent_iff i j).trans ⟨decide_eq_true, of_decide_eq_true⟩)
  have hval := (named_slot_iff cs hs (cs j) j).mpr rfl
  have hslot : (T.namedSlot j).slot = (cutSlotOf cs (cs j)).slot := Fin.ext hval.symm
  have reconstruct {X Y : CutSlot c} (hs : X.slot = Y.slot) (hk : X.kind = Y.kind)
      (hb : X.adjBelow = Y.adjBelow) (ha : X.adjAbove = Y.adjAbove) : X = Y := by
    cases X; cases Y; cases hs; cases hk; cases hb; cases ha; rfl
  apply reconstruct hslot
  · exact hT.kind_eq j
  · simp only [Table.namedSlot, cutSlotOf, ht]
  · simp only [Table.namedSlot, cutSlotOf, ht]

/-- Whether an open slot can contain a cut. The exterior slots have
no representatives since the bottom and top cuts are named. -/
def Table.openExists {c : Nat} (T : Table c) (s : Fin (2 * c + 1)) : Bool :=
  match PrecedenceSlots.lowerIndex s, PrecedenceSlots.upperIndex s with
  | some i, some j => !T.adjacent i j
  | _, _ => false

private theorem openExists_correct {c : Nat} {T : Table c} {cs : Fin c → TreeCut}
    (hT : T.Represents cs) (hs : StrictSorted cs) (paired : Paired cs)
    (s : Fin (2 * c + 1)) (even : s.val % 2 = 0) :
    T.openExists s = true ↔ treeCutOrder.Between (lower cs s) (upper cs s) := by
  by_cases hlo : 0 < s.val / 2
  · by_cases hup : s.val / 2 < c
    · let i : Fin c := ⟨s.val / 2 - 1, by omega⟩
      let j : Fin c := ⟨s.val / 2, hup⟩
      have ij : treeCutOrder.lt (cs i) (cs j) := hs i j (by dsimp [i, j]; omega)
      change T.openExists s = true ↔ treeCutOrder.Between (lower cs s) (upper cs s)
      simp only [Table.openExists, lower, upper, PrecedenceSlots.lowerIndex,
        PrecedenceSlots.upperIndex, hlo, hup, dite_true, Option.elim_some]
      change (!T.adjacent i j) = true ↔ treeCutOrder.Between (cs i) (cs j)
      rw [Bool.not_eq_true', ← Bool.not_eq_true, hT.adjacent_iff]
      change ¬ (treeCutOrder.lt (cs i) (cs j) ∧ ¬ treeCutOrder.Between (cs i) (cs j)) ↔ _
      simp [ij]
    · simp only [Table.openExists, PrecedenceSlots.lowerIndex, PrecedenceSlots.upperIndex,
        hlo, hup, dite_true, dite_false, Bool.false_eq_true]
      refine ⟨False.elim, ?_⟩
      rintro ⟨A, h1, h2⟩
      have hpos := (open_position_iff cs hs paired A s even).mpr ⟨h1, h2⟩
      have hsides := (even_position_iff cs hs A s even).mp hpos
      obtain ⟨i, hi⟩ := paired.full_named
      have hiA := hsides.1 i (by have := i.isLt; omega)
      rw [hi] at hiA
      exact treeCutOrder.irrefl _ (treeCutOrder.lt_of_lt_le hiA (treeCut_le_full A))
  · simp only [Table.openExists, PrecedenceSlots.lowerIndex, hlo, dite_false, Bool.false_eq_true]
    refine ⟨False.elim, ?_⟩
    rintro ⟨A, h1, h2⟩
    have hpos := (open_position_iff cs hs paired A s even).mpr ⟨h1, h2⟩
    have hsides := (even_position_iff cs hs A s even).mp hpos
    obtain ⟨i, hi⟩ := paired.empty_named
    have hAi := hsides.2 i (by omega)
    rw [hi] at hAi
    exact treeCutOrder.irrefl _ (treeCutOrder.lt_of_lt_le hAi (treeCut_empty_le A))

def Table.validSlot {c : Nat} (T : Table c) (S : CutSlot c) : Bool :=
  match namedIndex S with
  | some j => decide (S = T.namedSlot j)
  | none => T.openExists S.slot && decide
    (S.kind ≠ .empty ∧ S.kind ≠ .full ∧ S.adjBelow = false ∧ S.adjAbove = false)

theorem Table.validSlot_iff {c : Nat} {T : Table c} {cs : Fin c → TreeCut}
    (hT : T.Represents cs) (hs : StrictSorted cs) (paired : Paired cs) (S : CutSlot c) :
    T.validSlot S = true ↔ ∃ A, cutSlotOf cs A = S := by
  cases h : namedIndex S with
  | some j =>
    simp only [Table.validSlot, h, decide_eq_true_eq, namedSlot_correct hT hs j]
    refine ⟨fun he => ⟨cs j, he.symm⟩, ?_⟩
    rintro ⟨A, hA⟩
    have hh : namedIndex (cutSlotOf cs A) = some j := hA ▸ h
    have he := (namedIndex_iff cs hs A j).mp hh
    exact hA.symm.trans (congrArg (cutSlotOf cs) he)
  | none =>
    have he : S.slot.val % 2 = 0 := by
      by_cases ho : S.slot.val % 2 = 1
      · simp [namedIndex, ho] at h
      · omega
    simp only [Table.validSlot, h, Bool.and_eq_true, decide_eq_true_eq,
      openExists_correct hT hs paired S.slot he]
    exact (open_realizable_iff cs hs paired S he).symm

private theorem even_of_unnamed {c : Nat} {s : CutSlot c} (h : namedIndex s = none) :
    s.slot.val % 2 = 0 := by
  by_cases ho : s.slot.val % 2 = 1
  · simp [namedIndex, ho] at h
  · omega

private theorem named_of_odd {c : Nat} {s : CutSlot c} (h : s.slot.val % 2 ≠ 0) :
    ∃ i, namedIndex s = some i := by
  have ho : s.slot.val % 2 = 1 := by omega
  let j : Fin c := ⟨s.slot.val / 2, by have := s.slot.isLt; omega⟩
  exact ⟨j, by simp [namedIndex, ho, j]⟩

private theorem adjacent_named {c : Nat} {cs : Fin c → TreeCut}
    (paired : Paired cs) {A B : TreeCut} (h : treeCutOrder.Gap .adjacent A B) :
    (∃ i, A = cs i) ↔ (∃ j, B = cs j) := by
  obtain ⟨p, rfl, rfl⟩ := treeCut_adjacent_iff.mp h
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := paired.through_named p ⟨i, hi.symm⟩
    exact ⟨j, hj.symm⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, hi⟩ := paired.before_named p ⟨j, hj.symm⟩
    exact ⟨i, hi.symm⟩

private theorem adjacent_unnamed_position {c : Nat} {cs : Fin c → TreeCut}
    (hs : StrictSorted cs) (paired : Paired cs) {A B : TreeCut}
    (h : treeCutOrder.Gap .adjacent A B) (hn : namedIndex (cutSlotOf cs A) = none) :
    (cutSlotOf cs A).slot = (cutSlotOf cs B).slot := by
  have hnA : ¬ ∃ i, A = cs i := by
    rintro ⟨i, hi⟩
    have := (namedIndex_iff cs hs A i).mpr hi
    rw [hn] at this
    cases this
  have hnB : ¬ ∃ j, B = cs j := fun he => hnA ((adjacent_named paired h).mpr he)
  let s := (cutSlotOf cs A).slot
  have he := even_of_unnamed hn
  have sides := (even_position_iff cs hs A s he).mp rfl
  refine ((even_position_iff cs hs B s he).mpr ⟨?_, ?_⟩).symm
  · intro i hi
    exact treeCutOrder.trans (sides.1 i hi) h.1
  · intro i hi
    have hAi := sides.2 i hi
    rcases treeCutOrder.total B (cs i) with heq | hlt | hgt
    · exact (hnB ⟨i, heq⟩).elim
    · exact hlt
    · exact (h.2 ⟨cs i, hAi, hgt⟩).elim

/-- Adjacency in distinct positions must be represented by named cuts. -/
def Table.namedGap {c : Nat} (T : Table c) (S U : CutSlot c) : Bool :=
  match namedIndex S, namedIndex U with
  | some i, some j => T.adjacent i j
  | _, _ => false

theorem namedGap_iff {c : Nat} {T : Table c} {cs : Fin c → TreeCut}
    (hT : T.Represents cs) (hs : StrictSorted cs) (paired : Paired cs)
    {A B : TreeCut} {S U : CutSlot c}
    (hA : cutSlotOf cs A = S) (hB : cutSlotOf cs B = U) (different : S.slot ≠ U.slot) :
    T.namedGap S U = true ↔ treeCutOrder.Gap .adjacent A B := by
  subst S
  subst U
  cases ha : namedIndex (cutSlotOf cs A) with
  | none =>
    simp only [Table.namedGap, ha, Bool.false_eq_true]
    exact ⟨False.elim, fun h => different (adjacent_unnamed_position hs paired h ha)⟩
  | some i =>
    have hl := (namedIndex_iff cs hs A i).mp ha
    cases hb : namedIndex (cutSlotOf cs B) with
    | none =>
      simp only [Table.namedGap, ha, hb, Bool.false_eq_true]
      refine ⟨False.elim, fun h => ?_⟩
      obtain ⟨j, hj⟩ := (adjacent_named paired h).mp ⟨i, hl⟩
      have hh := (namedIndex_iff cs hs B j).mpr hj
      rw [hb] at hh
      cases hh
    | some j =>
      have hu := (namedIndex_iff cs hs B j).mp hb
      simp only [Table.namedGap, ha, hb]
      rw [hl, hu]
      exact hT.adjacent_iff i j

theorem same_odd_singleton {c : Nat} {cs : Fin c → TreeCut} (hs : StrictSorted cs)
    {A B : TreeCut} {S U : CutSlot c}
    (hA : cutSlotOf cs A = S) (hB : cutSlotOf cs B = U) (pos : S.slot = U.slot)
    (odd : S.slot.val % 2 ≠ 0) : A = B := by
  obtain ⟨j, hj⟩ := named_of_odd odd
  have h := (namedIndex_iff cs hs A j).mp (hA ▸ hj)
  have index_eq {X Y : CutSlot c} (h : X.slot = Y.slot) : namedIndex X = namedIndex Y := by
    cases X
    cases Y
    cases h
    rfl
  have hjU := (index_eq pos).symm.trans hj
  exact h.trans ((namedIndex_iff cs hs B j).mp (hB ▸ hjU)).symm

private theorem same_open_adjacent {c : Nat} {cs : Fin c → TreeCut}
    (hs : StrictSorted cs) (paired : Paired cs) {S U : CutSlot c}
    (pos : S.slot = U.slot) (even : S.slot.val % 2 = 0)
    (occupiedS : ∃ A, cutSlotOf cs A = S) (occupiedU : ∃ B, cutSlotOf cs B = U) :
    (∃ A B, cutSlotOf cs A = S ∧ cutSlotOf cs B = U ∧ treeCutOrder.Gap .adjacent A B) ↔
      S.kind = .beforePoint ∧ U.kind = .throughPoint := by
  constructor
  · rintro ⟨A, B, hA, hB, hab⟩
    obtain ⟨p, h1, h2⟩ := treeCut_adjacent_iff.mp hab
    exact ⟨(congrArg CutSlot.kind hA).symm.trans (cutKindOf_eq_iff.mpr ⟨p, h1⟩),
      (congrArg CutSlot.kind hB).symm.trans (cutKindOf_eq_iff.mpr ⟨p, h2⟩)⟩
  · rintro ⟨hk, hu⟩
    have evenU := pos ▸ even
    obtain ⟨between, _, _, hsb, hsa⟩ := (open_realizable_iff cs hs paired S even).mp occupiedS
    obtain ⟨_, _, _, hub, hua⟩ := (open_realizable_iff cs hs paired U evenU).mp occupiedU
    obtain ⟨p, q, hp, hpq, hq⟩ := point_window between
    have hmid := treeCut_before_lt_through p
    have hRight := treeCutOrder.trans (treeCut_through_lt_through_iff.mpr hpq) hq
    refine ⟨TreeCut.before p, TreeCut.through p, ?_, ?_, treeCut_adjacent_iff.mpr ⟨p, rfl, rfl⟩⟩
    · apply (open_slot_iff cs hs paired _ S even).mpr
      exact ⟨⟨hp, treeCutOrder.trans hmid hRight⟩, hk ▸ ⟨p, rfl⟩, hsb, hsa⟩
    · apply (open_slot_iff cs hs paired _ U evenU).mpr
      refine ⟨?_, hu ▸ ⟨p, rfl⟩, hub, hua⟩
      rw [← pos]
      exact ⟨treeCutOrder.trans hp hmid, hRight⟩

private theorem same_open_interior {c : Nat} {cs : Fin c → TreeCut}
    (hs : StrictSorted cs) (paired : Paired cs) {S U : CutSlot c}
    (pos : S.slot = U.slot) (even : S.slot.val % 2 = 0)
    (occupiedS : ∃ A, cutSlotOf cs A = S) (occupiedU : ∃ B, cutSlotOf cs B = U) :
    ∃ A B, cutSlotOf cs A = S ∧ cutSlotOf cs B = U ∧ treeCutOrder.Between A B := by
  have evenU := pos ▸ even
  obtain ⟨between, hse, hsf, hsb, hsa⟩ := (open_realizable_iff cs hs paired S even).mp occupiedS
  obtain ⟨_, hue, huf, hub, hua⟩ := (open_realizable_iff cs hs paired U evenU).mp occupiedU
  obtain ⟨hL, hU⟩ := open_endpoints hs paired between
  obtain ⟨Z, hLZ, hZU⟩ := between
  have hLU := treeCutOrder.trans hLZ hZU
  obtain ⟨A, hLA, hAU, hka, hAZ⟩ := coinitial_kind hLU hLZ hL S.kind hse hsf
  obtain ⟨B, hLB, hBU, hkb, hZB⟩ := cofinal_kind hLU hZU hU U.kind hue huf
  refine ⟨A, B, (open_slot_iff cs hs paired A S even).mpr ⟨⟨hLA, hAU⟩, hka, hsb, hsa⟩,
    (open_slot_iff cs hs paired B U evenU).mpr ⟨?_, hkb, hub, hua⟩, Z, hAZ, hZB⟩
  rw [← pos]
  exact ⟨hLB, hBU⟩

/-- Check the gap prescribed between the two occupied unary slots. -/
def Table.gapCheck {c : Nat} (T : Table c) (S U : CutSlot c) (g : AxisOrder.GapKind) : Bool :=
  if S.slot = U.slot then
    match g with
    | .equal => decide (S = U)
    | .adjacent => decide (S.slot.val % 2 = 0 ∧ S.kind = .beforePoint ∧ U.kind = .throughPoint)
    | .withInterior => decide (S.slot.val % 2 = 0)
  else
    decide (S.slot.val < U.slot.val) &&
      (match g with
      | .equal => false
      | .adjacent => T.namedGap S U
      | .withInterior => !T.namedGap S U)

private theorem gap_le {A B : TreeCut} {g : AxisOrder.GapKind} (h : treeCutOrder.Gap g A B) :
    treeCutOrder.le A B := by
  cases g with
  | equal => exact Or.inl h
  | adjacent => exact Or.inr h.1
  | withInterior => obtain ⟨_, h1, h2⟩ := h; exact Or.inr (treeCutOrder.trans h1 h2)

private theorem gapCheck_iff {c : Nat} {T : Table c} {cs : Fin c → TreeCut}
    (hT : T.Represents cs) (hs : StrictSorted cs) (paired : Paired cs) (S U : CutSlot c)
    (g : AxisOrder.GapKind) (occupiedS : ∃ A, cutSlotOf cs A = S)
    (occupiedU : ∃ B, cutSlotOf cs B = U) :
    T.gapCheck S U g = true ↔
      ∃ A B, cutSlotOf cs A = S ∧ cutSlotOf cs B = U ∧ treeCutOrder.Gap g A B := by
  by_cases pos : S.slot = U.slot
  · unfold Table.gapCheck
    rw [ite_eq_left pos]
    cases g with
    | equal =>
      simp only [decide_eq_true_eq, AxisOrder.Gap]
      constructor
      · rintro rfl
        obtain ⟨A, hA⟩ := occupiedS
        exact ⟨A, A, hA, hA, rfl⟩
      · rintro ⟨A, _, hA, hB, rfl⟩
        exact hA.symm.trans hB
    | adjacent =>
      simp only [decide_eq_true_eq]
      by_cases even : S.slot.val % 2 = 0
      · simp only [even, true_and]
        exact (same_open_adjacent hs paired pos even occupiedS occupiedU).symm
      · simp only [even, false_and]
        refine ⟨False.elim, ?_⟩
        rintro ⟨A, B, hA, hB, hgap⟩
        exact treeCutOrder.irrefl A (same_odd_singleton hs hA hB pos even ▸ hgap.1)
    | withInterior =>
      simp only [decide_eq_true_eq]
      constructor
      · exact fun even => same_open_interior hs paired pos even occupiedS occupiedU
      · rintro ⟨A, B, hA, hB, Z, hZ1, hZ2⟩
        apply Classical.byContradiction
        intro even
        have he := same_odd_singleton hs hA hB pos even
        have hAB := treeCutOrder.trans hZ1 hZ2
        rw [he] at hAB
        exact treeCutOrder.irrefl B hAB
  · simp only [Table.gapCheck, pos, ite_false, Bool.and_eq_true, decide_eq_true_eq]
    have ascending {A B : TreeCut} (hA : cutSlotOf cs A = S) (hB : cutSlotOf cs B = U) :
        S.slot.val < U.slot.val ↔ treeCutOrder.lt A B := by
      constructor
      · intro h
        apply lt_of_position_lt hs
        rwa [hA, hB]
      · intro hab
        rcases Nat.lt_trichotomy S.slot.val U.slot.val with h | he | h
        · exact h
        · exact (pos (Fin.ext he)).elim
        · have hba : treeCutOrder.lt B A := lt_of_position_lt hs (by rwa [hB, hA])
          exact (treeCutOrder.irrefl A (treeCutOrder.trans hab hba)).elim
    have strict {A B : TreeCut} (hA : cutSlotOf cs A = S) (hB : cutSlotOf cs B = U)
        (h : treeCutOrder.le A B) : treeCutOrder.lt A B := by
      rcases h with rfl | h
      · exact (pos (congrArg CutSlot.slot (hA.symm.trans hB))).elim
      · exact h
    obtain ⟨A, hA⟩ := occupiedS
    obtain ⟨B, hB⟩ := occupiedU
    cases g with
    | equal =>
      simp only [Bool.false_eq_true, and_false, AxisOrder.Gap]
      refine ⟨False.elim, ?_⟩
      rintro ⟨x, _, hx, hy, rfl⟩
      exact pos (congrArg CutSlot.slot (hx.symm.trans hy))
    | adjacent =>
      constructor
      · rintro ⟨_, h⟩
        exact ⟨A, B, hA, hB, (namedGap_iff hT hs paired hA hB pos).mp h⟩
      · rintro ⟨x, y, hx, hy, h⟩
        exact ⟨(ascending hx hy).mpr h.1, (namedGap_iff hT hs paired hx hy pos).mpr h⟩
    | withInterior =>
      simp only [Bool.not_eq_true', ← Bool.not_eq_true]
      constructor
      · rintro ⟨hl, h⟩
        refine ⟨A, B, hA, hB, ?_⟩
        apply Classical.byContradiction
        intro hn
        exact h ((namedGap_iff hT hs paired hA hB pos).mpr ⟨(ascending hA hB).mp hl, hn⟩)
      · rintro ⟨x, y, hx, hy, h⟩
        refine ⟨(ascending hx hy).mpr (strict hx hy (gap_le h)), fun hn => ?_⟩
        exact ((namedGap_iff hT hs paired hx hy pos).mp hn).2 h

theorem pairCell_iff {c : Nat} (cs : Fin c → TreeCut) (o : PairOrbit c) (A B : TreeCut) :
    PairCell cs o A B ↔ cutSlotOf cs A = o.loSlot ∧ cutSlotOf cs B = o.hiSlot ∧
      treeCutOrder.Gap o.gap A B := by
  classical
  have gap_iff (hab : treeCutOrder.le A B) :
      (pairOrbitOf cs A B).gap = o.gap ↔ treeCutOrder.Gap o.gap A B := by
    rcases hab with rfl | h
    · have hbetween : ¬ treeCutOrder.Between A A := fun ⟨_, h1, h2⟩ =>
        treeCutOrder.irrefl _ (treeCutOrder.trans h1 h2)
      cases o.gap <;> simp [pairOrbitOf, AxisOrder.Gap, treeCutOrder.irrefl, hbetween]
    · have hne : A ≠ B := fun he => treeCutOrder.irrefl _ (he ▸ h)
      by_cases hi : treeCutOrder.Between A B <;>
        cases o.gap <;> simp [pairOrbitOf, AxisOrder.Gap, hne, h, hi]
  constructor
  · rintro ⟨hab, ho⟩
    exact ⟨congrArg PairOrbit.loSlot ho, congrArg PairOrbit.hiSlot ho,
      (gap_iff hab).mp (congrArg PairOrbit.gap ho)⟩
  · rintro ⟨hl, hu, hg⟩
    have he := (gap_iff (gap_le hg)).mpr hg
    refine ⟨gap_le hg, ?_⟩
    have ext {x y : PairOrbit c} (hl : x.loSlot = y.loSlot) (hu : x.hiSlot = y.hiSlot)
        (hg : x.gap = y.gap) : x = y := by
      cases x
      cases y
      cases hl
      cases hu
      cases hg
      rfl
    exact ext hl hu he

/-- A computable check for realizability of one cut-pair descriptor. -/
def Table.validPair {c : Nat} (T : Table c) (o : PairOrbit c) : Bool :=
  T.validSlot o.loSlot && T.validSlot o.hiSlot && T.gapCheck o.loSlot o.hiSlot o.gap

theorem Table.validPair_iff {c : Nat} {T : Table c} {cs : Fin c → TreeCut}
    (hT : T.Represents cs) (hs : StrictSorted cs) (paired : Paired cs) (o : PairOrbit c) :
    T.validPair o = true ↔ ∃ A B, PairCell cs o A B := by
  simp only [Table.validPair, Bool.and_eq_true, Table.validSlot_iff hT hs paired]
  constructor
  · rintro ⟨⟨hS, hU⟩, hg⟩
    obtain ⟨A, B, hA, hB, h⟩ := (gapCheck_iff hT hs paired _ _ _ hS hU).mp hg
    exact ⟨A, B, (pairCell_iff cs o A B).mpr ⟨hA, hB, h⟩⟩
  · rintro ⟨A, B, h⟩
    obtain ⟨hA, hB, hg⟩ := (pairCell_iff cs o A B).mp h
    have hS : ∃ a, cutSlotOf cs a = o.loSlot := ⟨A, hA⟩
    have hU : ∃ b, cutSlotOf cs b = o.hiSlot := ⟨B, hB⟩
    exact ⟨⟨hS, hU⟩, (gapCheck_iff hT hs paired _ _ _ hS hU).mpr ⟨A, B, hA, hB, hg⟩⟩

/-- Factorized finite occupancy test for free profiles. -/
def validOrbit {k q c : Nat} (T : Fin q → Table c) (o : FreeOrbit k q c) : Bool :=
  (List.finRange q).all fun i => (T i).validPair (o.axisOrbit i)

theorem validOrbit_iff {k q c : Nat} {K : AxisConstants q c} (T : Fin q → Table c)
    (consistent : ∀ i, (T i).Represents (K.axisConsts i)) (paired : ∀ i, Paired (K.axisConsts i))
    (o : FreeOrbit k q c) :
    validOrbit T o = true ↔ ∃ x, freeOrbitOf K x = o := by
  simp only [validOrbit, List.all_eq_true, List.mem_finRange, true_implies, occupied_iff_axes]
  exact forall_congr' fun i => Table.validPair_iff (consistent i) (K.axisSorted i) (paired i) _

/-- Enumerate exactly the occupied descriptors from the finite tables. -/
def enumerate {k q c : Nat} (T : Fin q → Table c) : List (FreeOrbit k q c) :=
  FreeOrbitEnumeration.enumerate (validOrbit T)

theorem mem_enumerate_iff {k q c : Nat} {K : AxisConstants q c} (T : Fin q → Table c)
    (consistent : ∀ i, (T i).Represents (K.axisConsts i)) (paired : ∀ i, Paired (K.axisConsts i))
    (o : FreeOrbit k q c) :
    o ∈ enumerate T ↔ ∃ x, freeOrbitOf K x = o := by
  rw [enumerate, FreeOrbitEnumeration.mem_enumerate]
  exact validOrbit_iff T consistent paired o

theorem mem_enumerate_fromKinds_iff {k q c : Nat} {K : AxisConstants q c}
    (kind : Fin q → Fin c → CutKind) (paired : ∀ i, Paired (K.axisConsts i))
    (hk : ∀ i j, kind i j = cutKindOf (K.axisConsts i j)) (o : FreeOrbit k q c) :
    o ∈ enumerate (fun i => Table.fromKinds (kind i)) ↔ ∃ x, freeOrbitOf K x = o :=
  mem_enumerate_iff _ (fun i => Table.fromKinds_represents (K.axisSorted i) (paired i) _ (hk i)) paired o

end FO2PO.CutPairCheck

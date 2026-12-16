import FO2PO.FreeOrbitBounds

/-! Executable precedence slots relative to a finite list of sorted points. -/
namespace FO2PO.PrecedenceSlots

open ModelPrep TreeRegisters OrbitPairs Reconstruction CutOrbits FreeOrbitBounds TreeQueries TreeQueryCompiler

abbrev Node := List Bool

def Sorted (pc : Fin c → Node) : Prop :=
  ∀ i j, i.val < j.val → treeLt (pc i) (pc j)

def belowCount (pc : Fin c → Node) (p : Node) : Nat :=
  ((List.finRange c).filter (fun i => treeLtB (pc i) p)).length

def equalHit (pc : Fin c → Node) (p : Node) : Bool :=
  (List.finRange c).any (fun i => pc i == p)

def slotCode (pc : Fin c → Node) (p : Node) : Nat :=
  2 * belowCount pc p + (if equalHit pc p then 1 else 0)

theorem slotCode_correct (pc : Fin c → Node) (p : Node) :
    slotCode pc p = (precSlotOf pc p).val := by
  classical
  have hlt : (fun i => decide (treeCutOrder.lt (TreeCut.before (pc i)) (TreeCut.before p))) =
      (fun i => treeLtB (pc i) p) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    exact decide_eq_true_iff.trans (treeCut_before_lt_before_iff.trans (treeLtB_eq_true _ _).symm)
  have he : (fun i => decide (TreeCut.before (pc i) = TreeCut.before p)) = (fun i => pc i == p) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, beq_iff_eq]
    exact ⟨treeCut_before_inj, congrArg TreeCut.before⟩
  unfold slotCode belowCount equalHit precSlotOf
  simp only [cutSlotOf, hlt, he]
  split <;> simp_all

theorem below_index_iff (pc : Fin c → Node) (hsort : Sorted pc) (p : Node) (i : Fin c) :
    treeLt (pc i) p ↔ i.val < belowCount pc p := by
  rw [← treeLtB_eq_true]
  exact filter_finRange_downward c _ (fun x y hxy hp =>
    (treeLtB_eq_true _ _).mpr (treeLt_trans (hsort x y hxy) ((treeLtB_eq_true _ _).mp hp))) i

theorem equalHit_iff (pc : Fin c → Node) (p : Node) :
    equalHit pc p = true ↔ ∃ i, pc i = p := by
  simp only [equalHit, List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq]

private theorem belowCount_le (pc : Fin c → Node) (p : Node) : belowCount pc p ≤ c := by
  simpa [belowCount] using (List.length_filter_le (p := fun i => treeLtB (pc i) p) (l := List.finRange c))

private theorem belowCount_at (pc : Fin c → Node) (hsort : Sorted pc) (i : Fin c) :
    belowCount pc (pc i) = i.val := by
  let n := belowCount pc (pc i)
  have hnle : n ≤ c := belowCount_le pc _
  have hii : ¬ i.val < n := fun hi => treeLt_irrefl _ ((below_index_iff pc hsort _ i).mpr hi)
  by_cases hin : n < i.val
  · let j : Fin c := ⟨n, by have := i.isLt; omega⟩
    have ht : treeLt (pc j) (pc i) := hsort j i hin
    have hj : n < n := (below_index_iff pc hsort _ j).mp ht
    omega
  · omega

def lowerIndex (s : Fin (2 * c + 1)) : Option (Fin c) :=
  if h : 0 < s.val / 2 then
    some ⟨s.val / 2 - 1, by have := s.isLt; omega⟩
  else none

def upperIndex (s : Fin (2 * c + 1)) : Option (Fin c) :=
  if h : s.val / 2 < c then some ⟨s.val / 2, h⟩ else none

def OpenSpan (left right : Option Node) (p : Node) : Prop :=
  (∀ a, left = some a → treeLt a p) ∧ (∀ b, right = some b → treeLt p b)

def Cell (pc : Fin c → Node) (s : Fin (2 * c + 1)) (p : Node) : Prop :=
  if s.val % 2 = 0 then OpenSpan ((lowerIndex s).map pc) ((upperIndex s).map pc) p
  else ∃ i : Fin c, i.val = s.val / 2 ∧ p = pc i

private theorem span_iff (pc : Fin c → Node) (hsort : Sorted pc)
    (s : Fin (2 * c + 1)) (p : Node) :
    OpenSpan ((lowerIndex s).map pc) ((upperIndex s).map pc) p ↔
      (∀ i, i.val < s.val / 2 → treeLt (pc i) p) ∧
      (∀ i, s.val / 2 ≤ i.val → treeLt p (pc i)) := by
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor
    · intro i hi
      have hpos : 0 < s.val / 2 := by omega
      let j : Fin c := ⟨s.val / 2 - 1, by have := s.isLt; omega⟩
      have hleft : lowerIndex s = some j := by simp [lowerIndex, hpos, j]
      have hj := hlo (pc j) (by rw [hleft]; rfl)
      by_cases he : i.val = j.val
      · exact (Fin.ext he : i = j).symm ▸ hj
      · exact treeLt_trans (hsort i j (by dsimp [j] at he ⊢; omega)) hj
    · intro i hi
      have hlt : s.val / 2 < c := Nat.lt_of_le_of_lt hi i.isLt
      let j : Fin c := ⟨s.val / 2, hlt⟩
      have hright : upperIndex s = some j := by simp [upperIndex, hlt, j]
      have hj := hhi (pc j) (by rw [hright]; rfl)
      by_cases he : j.val = i.val
      · exact (Fin.ext he : j = i) ▸ hj
      · exact treeLt_trans hj (hsort j i (by dsimp [j] at he ⊢; omega))
  · rintro ⟨hl, hr⟩
    constructor
    · intro a ha
      by_cases h : 0 < s.val / 2
      · simp only [lowerIndex, h, dite_true, Option.map_some, Option.some.injEq] at ha
        exact ha ▸ hl ⟨s.val / 2 - 1, by have := s.isLt; omega⟩ (by dsimp; omega)
      · simp [lowerIndex, h] at ha
    · intro a ha
      by_cases h : s.val / 2 < c
      · simp only [upperIndex, h, dite_true, Option.map_some, Option.some.injEq] at ha
        exact ha ▸ hr ⟨s.val / 2, h⟩ (Nat.le_refl _)
      · simp [upperIndex, h] at ha

/-- A numeric slot is exactly its indicated open interval or named point. -/
theorem cell_iff (pc : Fin c → Node) (hsort : Sorted pc) (s : Fin (2 * c + 1)) (p : Node) :
    precSlotOf pc p = s ↔ Cell pc s p := by
  have hval := slotCode_correct pc p
  by_cases he : equalHit pc p = true
  · obtain ⟨i, hi⟩ := (equalHit_iff pc p).mp he
    have hn : belowCount pc p = i.val := hi ▸ belowCount_at pc hsort i
    have hv : (precSlotOf pc p).val = 2 * i.val + 1 := by simp [← hval, slotCode, he, hn]
    constructor
    · intro h
      have hs : s.val = 2 * i.val + 1 := h ▸ hv
      have hodd : ¬ s.val % 2 = 0 := by omega
      simpa only [Cell, hodd, ite_false] using (show ∃ j : Fin c, j.val = s.val / 2 ∧ p = pc j from ⟨i, by omega, hi.symm⟩)
    · intro h
      by_cases hev : s.val % 2 = 0
      · obtain ⟨hl, hr⟩ := (span_iff pc hsort s p).mp (by simpa only [Cell, hev, ite_true] using h)
        by_cases hlt : i.val < s.val / 2
        · exact False.elim (treeLt_irrefl _ (hi.symm ▸ hl i hlt))
        · exact False.elim (treeLt_irrefl _ (hi.symm ▸ hr i (by omega)))
      · simp only [Cell, hev, ite_false] at h
        obtain ⟨j, hj, hp⟩ := h
        have hij : i.val = j.val := by
          rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
          · exact False.elim (treeLt_irrefl _ (hp.symm ▸ hi ▸ hsort i j hlt))
          · exact heq
          · exact False.elim (treeLt_irrefl _ (hi.symm ▸ hp ▸ hsort j i hgt))
        exact Fin.ext (by omega)
  · have hv : (precSlotOf pc p).val = 2 * belowCount pc p := by simp [← hval, slotCode, he]
    constructor
    · intro h
      have hs : s.val = 2 * belowCount pc p := h ▸ hv
      have hev : s.val % 2 = 0 := by omega
      unfold Cell
      rw [ite_eq_left hev, span_iff pc hsort]
      constructor
      · intro i hi
        exact (below_index_iff pc hsort p i).mpr (by omega)
      · intro i hi
        rcases treeLt_total p (pc i) with hpe | hlt | hgt
        · exact False.elim (he ((equalHit_iff pc p).mpr ⟨i, hpe.symm⟩))
        · exact hlt
        · have := (below_index_iff pc hsort p i).mp hgt
          omega
    · intro h
      by_cases hev : s.val % 2 = 0
      · have hnle := belowCount_le pc p
        have hspan : OpenSpan ((lowerIndex s).map pc) ((upperIndex s).map pc) p := by
          simpa only [Cell, hev, ite_true] using h
        obtain ⟨hl, hr⟩ := (span_iff pc hsort s p).mp hspan
        have hd : s.val / 2 = belowCount pc p := by
          by_cases hlt : s.val / 2 < belowCount pc p
          · let i : Fin c := ⟨s.val / 2, by omega⟩
            have hcontr := treeLt_trans (hr i (Nat.le_refl _)) ((below_index_iff pc hsort p i).mpr hlt)
            exact False.elim (treeLt_irrefl _ hcontr)
          · by_cases hgt : belowCount pc p < s.val / 2
            · let i : Fin c := ⟨belowCount pc p, by have := s.isLt; omega⟩
              have := (below_index_iff pc hsort p i).mp (hl i hgt)
              change belowCount pc p < belowCount pc p at this
              omega
            · omega
        exact Fin.ext (by omega)
      · simp only [Cell, hev, ite_false] at h
        obtain ⟨i, _, hi⟩ := h
        exact False.elim (he ((equalHit_iff pc p).mpr ⟨i, hi.symm⟩))

/-- Choose a point in a nonempty open span using only the endpoints. -/
def spanPoint (lo hi : Option Node)
    (gap : ∀ a b, lo = some a → hi = some b → treeLt a b) :
    {p : Node // OpenSpan lo hi p} := by
  cases lo <;> cases hi
  · exact ⟨[], by simp [OpenSpan]⟩
  · rename_i b
    exact ⟨b ++ [false], by simpa [OpenSpan] using treeLt_append_false b⟩
  · rename_i a
    exact ⟨a ++ [true], by simpa [OpenSpan] using treeLt_append_true a⟩
  · rename_i a b
    let p := treeMid a b (gap a b rfl rfl)
    exact ⟨p, by simpa [OpenSpan] using p.property⟩

private theorem slotGap (pc : Fin c → Node) (hsort : Sorted pc) (s : Fin (2 * c + 1)) :
    ∀ a b, (lowerIndex s).map pc = some a → (upperIndex s).map pc = some b → treeLt a b := by
  intro a b ha hb
  by_cases hlo : 0 < s.val / 2
  · by_cases hhi : s.val / 2 < c
    · simp only [lowerIndex, upperIndex, hlo, hhi, dite_true, Option.map_some, Option.some.injEq] at ha hb
      rw [← ha, ← hb]
      exact hsort ⟨s.val / 2 - 1, by omega⟩ ⟨s.val / 2, hhi⟩ (by dsimp; omega)
    · simp [upperIndex, hhi] at hb
  · simp [lowerIndex, hlo] at ha

/-- Every precedence slot is inhabited. This function computes a witness
using the two neighboring constants, or its named constant for an odd slot. -/
def cellPoint (pc : Fin c → Node) (hsort : Sorted pc) (s : Fin (2 * c + 1)) :
    {p : Node // Cell pc s p} := by
  by_cases h : s.val % 2 = 0
  · let p := spanPoint _ _ (slotGap pc hsort s)
    exact ⟨p, by simpa only [Cell, h, ite_true] using p.property⟩
  · have hn : s.val / 2 < c := by have := s.isLt; omega
    let j : Fin c := ⟨s.val / 2, hn⟩
    exact ⟨pc j, by simp only [Cell, h, ite_false]; exact ⟨j, rfl, rfl⟩⟩

private theorem aboveInSpan {lo hi : Option Node}
    (gap : ∀ a b, lo = some a → hi = some b → treeLt a b)
    {z : Node} (hz : ∀ b, hi = some b → treeLt z b) :
    ∃ p, OpenSpan lo hi p ∧ treeLt z p := by
  cases lo with
  | none =>
    let p := spanPoint (some z) hi (fun a b ha hb => (Option.some.inj ha) ▸ hz b hb)
    exact ⟨p, ⟨by simp, p.property.2⟩, p.property.1 z rfl⟩
  | some a =>
    let m := treeAxisOrder.high a z
    have hm (b : Node) (hb : hi = some b) : treeLt m b :=
      treeAxisOrder.high_select (P := fun p => treeLt p b) (gap a b rfl hb) (hz b hb)
    let p := spanPoint (some m) hi (fun a b ha hb => (Option.some.inj ha) ▸ hm b hb)
    have hmp := p.property.1 m rfl
    refine ⟨p, ⟨?_, p.property.2⟩, treeAxisOrder.lt_of_le_lt (treeAxisOrder.right_le_high a z) hmp⟩
    intro l hl
    obtain rfl := Option.some.inj hl
    exact treeAxisOrder.lt_of_le_lt (treeAxisOrder.left_le_high a z) hmp

private theorem belowInSpan {lo hi : Option Node}
    (gap : ∀ a b, lo = some a → hi = some b → treeLt a b)
    {z : Node} (hz : ∀ a, lo = some a → treeLt a z) :
    ∃ p, OpenSpan lo hi p ∧ treeLt p z := by
  cases hi with
  | none =>
    let p := spanPoint lo (some z) (fun a b ha hb => (Option.some.inj hb) ▸ hz a ha)
    exact ⟨p, ⟨p.property.1, by simp⟩, p.property.2 z rfl⟩
  | some b =>
    let m := treeAxisOrder.low b z
    have hm (a : Node) (ha : lo = some a) : treeLt a m :=
      treeAxisOrder.low_select (P := fun p => treeLt a p) (gap a b ha rfl) (hz a ha)
    let p := spanPoint lo (some m) (fun a b ha hb => (Option.some.inj hb) ▸ hm a ha)
    have hpm := p.property.2 m rfl
    refine ⟨p, ⟨p.property.1, ?_⟩, treeAxisOrder.lt_of_lt_le hpm (treeAxisOrder.low_le_right b z)⟩
    intro r hr
    obtain rfl := Option.some.inj hr
    exact treeAxisOrder.lt_of_lt_le hpm (treeAxisOrder.low_le_left b z)

private def upperCut : Option Node → TreeCut
  | none => TreeCut.full
  | some b => TreeCut.before b

private def lowerCut : Option Node → TreeCut
  | none => TreeCut.empty
  | some a => TreeCut.through a

private theorem span_upper {lo hi : Option Node}
    (gap : ∀ a b, lo = some a → hi = some b → treeLt a b) (z : Node) :
    (upperCut hi).1 z ↔ ∃ p, OpenSpan lo hi p ∧ treeLt z p := by
  constructor
  · intro hz
    apply aboveInSpan gap
    intro b hb
    rw [hb] at hz
    exact hz
  · rintro ⟨p, hp, hz⟩
    cases hi with
    | none => trivial
    | some b => exact treeLt_trans hz (hp.2 b rfl)

private theorem span_lower {lo hi : Option Node}
    (gap : ∀ a b, lo = some a → hi = some b → treeLt a b) (z : Node) :
    (lowerCut lo).1 z ↔ ∀ p, OpenSpan lo hi p → treeLt z p := by
  constructor
  · intro hz p hp
    cases lo with
    | none => exact hz.elim
    | some a =>
      exact hz.elim (fun he => he.symm ▸ hp.1 a rfl) (fun hl => treeLt_trans hl (hp.1 a rfl))
  · intro h
    apply Classical.byContradiction
    intro hn
    have hz (a : Node) (ha : lo = some a) : treeLt a z := by
      have hna : ¬ (TreeCut.through a).1 z := by simpa only [ha, lowerCut] using hn
      rcases treeLt_total z a with he | hl | hg
      · exact (hna (Or.inl he)).elim
      · exact (hna (Or.inr hl)).elim
      · exact hg
    obtain ⟨p, hp, hl⟩ := belowInSpan gap hz
    exact treeLt_irrefl _ (treeLt_trans hl (h p hp))

private theorem reverse_le (a b : TreeCut) :
    (direction false).le a b ↔ treeCutOrder.le b a := by
  exact or_congr eq_comm Iff.rfl

private theorem exactSpan (lo hi : Option Node) (upper : Bool)
    (gap : ∀ a b, lo = some a → hi = some b → treeLt a b) :
    ExactBound (direction upper) (fun z => ∃ p, OpenSpan lo hi p ∧ TreeCut.before p = z)
      ⟨if upper then upperCut hi else lowerCut lo, false⟩ := by
  cases upper
  · constructor
    · rintro _ ⟨p, hp, rfl⟩
      exact (reverse_le _ _).mpr (treeCutOrder_le_iff.mpr (fun {z} hz => (span_lower gap z).mp hz p hp))
    · intro y hy
      apply (reverse_le _ _).mpr
      apply treeCutOrder_le_iff.mpr
      intro z hz
      exact (span_lower gap z).mpr fun p hp =>
        treeCutOrder_le_iff.mp ((reverse_le _ _).mp (hy (TreeCut.before p) ⟨p, hp, rfl⟩)) hz
    · constructor
      · intro h; cases h
      · rintro ⟨p, _, he⟩
        cases lo
        · exact (treeCut_before_ne_empty p he).elim
        · exact (treeCut_before_ne_through _ _ he).elim
  · constructor
    · rintro _ ⟨p, hp, rfl⟩
      exact treeCutOrder_le_iff.mpr (fun {z} hz => (span_upper gap z).mpr ⟨p, hp, hz⟩)
    · intro y hy
      apply treeCutOrder_le_iff.mpr
      intro z hz
      obtain ⟨p, hp, hzp⟩ := (span_upper gap z).mp hz
      exact treeCutOrder_le_iff.mp (hy (TreeCut.before p) ⟨p, hp, rfl⟩) hzp
    · constructor
      · intro h; cases h
      · rintro ⟨p, hp, he⟩
        cases hi with
        | none => exact (treeCut_before_ne_full p he).elim
        | some b =>
          exact (treeLt_irrefl _ (treeCut_before_inj he ▸ hp.2 b rfl)).elim

/-- The extremum code of the precedence coordinate. A left endpoint of
an open span is encoded by the closed cut through that point. -/
inductive CutRef (c : Nat) where
  | empty
  | full
  | before (i : Fin c)
  | through (i : Fin c)
  deriving DecidableEq, Repr

def CutRef.eval (pc : Fin c → Node) : CutRef c → TreeCut
  | .empty => TreeCut.empty
  | .full => TreeCut.full
  | .before i => TreeCut.before (pc i)
  | .through i => TreeCut.through (pc i)

def summaryCode (s : Fin (2 * c + 1)) (upper : Bool) : Summary (CutRef c) :=
  if he : s.val % 2 = 0 then
    ⟨if upper then (upperIndex s).elim .full CutRef.before
      else (lowerIndex s).elim .empty CutRef.through, false⟩
  else ⟨.before ⟨s.val / 2, by have := s.isLt; omega⟩, true⟩

private theorem exactSingleton (upper : Bool) (a : TreeCut) :
    ExactBound (direction upper) (· = a) ⟨a, true⟩ := by
  refine ⟨fun _ he => Or.inl he, fun y hy => hy a rfl, by simp⟩

theorem exactSlot (pc : Fin c → Node) (hsort : Sorted pc) (s : Fin (2 * c + 1)) (upper : Bool) :
    ExactBound (direction upper) (fun z => ∃ p, Cell pc s p ∧ TreeCut.before p = z)
      ((summaryCode s upper).map (CutRef.eval pc)) := by
  by_cases he : s.val % 2 = 0
  · have h := exactSpan ((lowerIndex s).map pc) ((upperIndex s).map pc) upper (slotGap pc hsort s)
    cases upper <;> cases hl : lowerIndex s <;> cases hr : upperIndex s <;>
      simpa [summaryCode, Summary.map, Cell, he, hl, hr, lowerCut, upperCut, CutRef.eval] using h
  · have hn : s.val / 2 < c := by have := s.isLt; omega
    let i : Fin c := ⟨s.val / 2, hn⟩
    have hP : (fun z => ∃ p, Cell pc s p ∧ TreeCut.before p = z) =
        (· = TreeCut.before (pc i)) := by
      funext z
      apply propext
      simp only [Cell, he, ite_false]
      constructor
      · rintro ⟨p, ⟨j, hj, rfl⟩, hz⟩
        have hji : j = i := Fin.ext hj
        exact (hji ▸ hz).symm
      · intro hz
        exact ⟨pc i, ⟨i, rfl, rfl⟩, hz.symm⟩
    rw [hP]
    simpa [summaryCode, Summary.map, he, CutRef.eval, i] using
      exactSingleton upper (TreeCut.before (pc i))

/-- When the other coordinates realize the given orbit, its precedence
projection fills its whole slot. -/
theorem projection_iff {k q c : Nat} (K : AxisConstants q c) (o : FreeOrbit k q c)
    (occupied : ∃ x, freeOrbitOf K x = o) (z : TreeCut) :
    Projection K o (fun x => TreeCut.before x.prec) z ↔
      ∃ p, Cell K.precConsts o.precSlot p ∧ TreeCut.before p = z := by
  constructor
  · rintro ⟨x, hx, heq⟩
    exact ⟨_, (cell_iff _ K.precSorted _ _).mp (congrArg FreeOrbit.precSlot hx), heq⟩
  · rintro ⟨p, hp, heq⟩
    obtain ⟨x, hx⟩ := occupied
    let y : FreeProfile k q := { x with prec := p }
    have hs := (cell_iff _ K.precSorted _ _).mpr hp
    refine ⟨y, ?_, heq⟩
    change { freeOrbitOf K x with precSlot := precSlotOf K.precConsts p } = o
    rw [hx, hs]

/-- Recover the exact precedence summary of an occupied free orbit from
its finite slot number and the precedence constants. -/
theorem exactProjection {k q c : Nat} (K : AxisConstants q c) (o : FreeOrbit k q c)
    (occupied : ∃ x, freeOrbitOf K x = o) (upper : Bool) :
    ExactBound (direction upper) (Projection K o (fun x => TreeCut.before x.prec))
      ((summaryCode o.precSlot upper).map (CutRef.eval K.precConsts)) := by
  have hp := funext fun z => propext (projection_iff K o occupied z)
  rw [hp]
  exact exactSlot K.precConsts K.precSorted o.precSlot upper

private theorem cell_position (pc : Fin c → Node) (hsort : Sorted pc)
    {s : Fin (2 * c + 1)} {p : Node} (hp : Cell pc s p) (j : Fin c) :
    (2 * j.val + 1 < s.val → treeLt (pc j) p) ∧
    (s.val < 2 * j.val + 1 → treeLt p (pc j)) ∧
    (s.val = 2 * j.val + 1 → p = pc j) := by
  by_cases he : s.val % 2 = 0
  · simp only [Cell, he, ite_true] at hp
    obtain ⟨hl, hr⟩ := (span_iff pc hsort s p).mp hp
    exact ⟨fun h => hl j (by omega), fun h => hr j (by omega), fun h => by omega⟩
  · simp only [Cell, he, ite_false] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    refine ⟨fun h => hsort j i (by omega), fun h => hsort i j (by omega), ?_⟩
    intro h
    exact congrArg pc (Fin.ext (by omega))

theorem cells_lt (pc : Fin c → Node) (hsort : Sorted pc)
    {s t : Fin (2 * c + 1)} {p q : Node}
    (hst : s.val < t.val) (hp : Cell pc s p) (hq : Cell pc t q) : treeLt p q := by
  have hj : s.val / 2 < c := by have := t.isLt; omega
  let j : Fin c := ⟨s.val / 2, hj⟩
  have left := cell_position pc hsort hp j
  have right := cell_position pc hsort hq j
  have jval : j.val = s.val / 2 := rfl
  by_cases he : s.val % 2 = 0
  · have hl := left.2.1 (by omega)
    by_cases hEq : t.val = 2 * j.val + 1
    · exact (right.2.2 hEq).symm ▸ hl
    · exact treeLt_trans hl (right.1 (by omega))
  · have hl := left.2.2 (by omega)
    exact hl.symm ▸ right.1 (by omega)

/-- The precedence-coordinate component of a free-to-free witness edge.
Two distinct points can be chosen in a single even slot. -/
def mayPrecede (s t : Fin (2 * c + 1)) : Bool :=
  decide (s.val < t.val) || ((s == t) && (s.val % 2 == 0))

theorem mayPrecede_iff (pc : Fin c → Node) (hsort : Sorted pc) (s t : Fin (2 * c + 1)) :
    mayPrecede s t = true ↔ ∃ p q, Cell pc s p ∧ Cell pc t q ∧ treeLt p q := by
  simp only [mayPrecede, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro (hlt | ⟨rfl, he⟩)
    · let p := cellPoint pc hsort s
      let q := cellPoint pc hsort t
      exact ⟨p, q, p.property, q.property, cells_lt pc hsort hlt p.property q.property⟩
    · let p := cellPoint pc hsort s
      have hp : OpenSpan ((lowerIndex s).map pc) ((upperIndex s).map pc) p :=
        by simpa only [Cell, he, ite_true] using p.property
      obtain ⟨q, hq, hlt⟩ := aboveInSpan (slotGap pc hsort s) hp.2
      exact ⟨p, q, p.property, by simpa only [Cell, he, ite_true] using hq, hlt⟩
  · rintro ⟨p, q, hp, hq, hl⟩
    rcases Nat.lt_trichotomy s.val t.val with hlt | heq | hgt
    · exact Or.inl hlt
    · have he : s = t := Fin.ext heq
      subst t
      right
      refine ⟨rfl, ?_⟩
      by_cases hm : s.val % 2 = 0
      · exact hm
      · simp only [Cell, hm, ite_false] at hp hq
        obtain ⟨j, hj, rfl⟩ := hp
        obtain ⟨i, hi, rfl⟩ := hq
        have hei : pc j = pc i := congrArg pc (Fin.ext (hj.trans hi.symm))
        rw [hei] at hl
        exact (treeLt_irrefl _ hl).elim
    · exact (treeLt_irrefl _ (treeLt_trans hl (cells_lt pc hsort hgt hq hp))).elim

/-- Directed existence in a precedence slot with the source already fixed. -/
theorem mayCompare_iff (pc : Fin c → Node) (sorted : Sorted pc) (p : Node)
    (t : Fin (2 * c + 1)) (upper : Bool) :
    (if upper then mayPrecede (precSlotOf pc p) t else mayPrecede t (precSlotOf pc p)) = true ↔
      ∃ v, precSlotOf pc v = t ∧ (if upper then treeLt p v else treeLt v p) := by
  let s := precSlotOf pc p
  have hp := (cell_iff pc sorted s p).mp rfl
  cases upper
  · simp only [Bool.false_eq_true, ite_false, mayPrecede, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro (h | ⟨he, even⟩)
      · let v := cellPoint pc sorted t
        exact ⟨v, (cell_iff pc sorted t v).mpr v.property, cells_lt pc sorted h v.property hp⟩
      · subst t
        have hs : s.val % 2 = 0 := even
        have span : OpenSpan ((lowerIndex s).map pc) ((upperIndex s).map pc) p := by
          simpa only [Cell, hs, ite_true] using hp
        obtain ⟨v, hv, lt⟩ := belowInSpan (slotGap pc sorted s) span.1
        exact ⟨v, (cell_iff pc sorted s v).mpr (by simpa only [Cell, hs, ite_true] using hv), lt⟩
    · rintro ⟨v, hv, lt⟩
      have hc := (mayPrecede_iff pc sorted t s).mpr ⟨v, p, (cell_iff pc sorted t v).mp hv, hp, lt⟩
      simpa only [mayPrecede, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using hc
  · simp only [ite_true, mayPrecede, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro (h | ⟨he, even⟩)
      · let v := cellPoint pc sorted t
        exact ⟨v, (cell_iff pc sorted t v).mpr v.property, cells_lt pc sorted h hp v.property⟩
      · subst t
        have hs : s.val % 2 = 0 := even
        have span : OpenSpan ((lowerIndex s).map pc) ((upperIndex s).map pc) p := by
          simpa only [Cell, hs, ite_true] using hp
        obtain ⟨v, hv, lt⟩ := aboveInSpan (slotGap pc sorted s) span.2
        exact ⟨v, (cell_iff pc sorted s v).mpr (by simpa only [Cell, hs, ite_true] using hv), lt⟩
    · rintro ⟨v, hv, lt⟩
      have hc := (mayPrecede_iff pc sorted s t).mpr ⟨p, v, hp, (cell_iff pc sorted t v).mp hv, lt⟩
      simpa only [mayPrecede, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using hc

end FO2PO.PrecedenceSlots

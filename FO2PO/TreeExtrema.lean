import FO2PO.TreeRegisters
import FO2PO.CutOrbits

namespace FO2PO.TreeExtrema

open TreeRegisters ModelPrep BuchiTree

abbrev Node := List Bool

/-- Each axis has one data register and two registers for its claimed extrema.
The last register of the compiled automaton stores the witness path's target. -/
structure Layout (k r : Nat) where
  value : Fin k → Fin r
  lower : Fin k → Fin r
  upper : Fin k → Fin r

private def axis (i : Fin (2 * k)) : Fin k :=
  ⟨i.val % k, Nat.mod_lt _ (by have := i.isLt; omega)⟩

private def next (i : Fin (2 * k)) : Fin (2 * k) :=
  ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by have := i.isLt; omega)⟩

/-- Tags below `k` request an infimum witness, and the others a supremum witness. -/
private def extremum (L : Layout k r) (i : Fin (2 * k)) : Fin r :=
  if i.val < k then L.lower (axis i) else L.upper (axis i)

/-- The start flag marks the node at which a new finite witness path begins. -/
structure Mark (k : Nat) where
  tag : Fin (2 * k)
  start : Bool

private def Mark.encode (m : Mark k) : Fin (2 * k * 2) :=
  ⟨m.tag.val * 2 + m.start.toNat, by
    have h := m.tag.isLt
    cases m.start <;> simp_all [Bool.toNat] <;> omega⟩

private def Mark.decode (n : Fin (2 * k * 2)) : Mark k :=
  ⟨⟨n.val / 2, by have := n.isLt; omega⟩, n.val % 2 == 1⟩

private theorem Mark.decode_encode (m : Mark k) : decode m.encode = m := by
  cases m with
  | mk i b =>
    have hi := i.isLt
    cases b <;> simp [encode, decode, Bool.toNat, Fin.ext_iff] <;> omega

private def pack (q : Fin s) (m : Mark k) : Fin (s * (2 * k * 2)) :=
  ⟨q.val * (2 * k * 2) + m.encode.val, by
    have h := Nat.mul_le_mul_right (2 * k * 2) (Nat.succ_le_of_lt q.isLt)
    have hm := m.encode.isLt
    rw [Nat.succ_mul] at h
    omega⟩

private def state (z : Fin (s * (2 * k * 2))) : Fin s :=
  ⟨z.val / (2 * k * 2), by
    apply Nat.div_lt_of_lt_mul
    simpa only [Nat.mul_comm (2 * k * 2) s] using z.isLt⟩

private def mark (z : Fin (s * (2 * k * 2))) : Mark k :=
  Mark.decode ⟨z.val % (2 * k * 2), Nat.mod_lt _ (by
    cases k with
    | zero => exact (Nat.not_lt_zero z.val (by simpa using z.isLt)).elim
    | succ k => omega)⟩

private theorem state_pack (q : Fin s) (m : Mark k) : state (pack q m) = q := by
  have hm := m.encode.isLt
  apply Fin.ext
  change (q.val * (2 * k * 2) + m.encode.val) / (2 * k * 2) = q.val
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hm, Nat.add_zero]

private theorem mark_pack (q : Fin s) (m : Mark k) : mark (pack q m) = m := by
  refine Eq.trans (b := Mark.decode m.encode) ?_ m.decode_encode
  apply congrArg Mark.decode
  apply Fin.ext
  change (q.val * (2 * k * 2) + m.encode.val) % (2 * k * 2) = m.encode.val
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt m.encode.isLt]

private abbrev center : Fin 3 := ⟨0, by decide⟩
private abbrev leftChild : Fin 3 := ⟨1, by decide⟩
private abbrev rightChild : Fin 3 := ⟨2, by decide⟩

private def cell (b : Fin 3) (i : Fin r) : Fin (3 * (r + 1)) :=
  blockIdx (r + 1) b (i.castAdd 1)

private def target (b : Fin 3) : Fin (3 * (r + 1)) :=
  blockIdx (r + 1) b (Fin.last r)

/-- The gap includes the target and excludes the claimed extremum. -/
def GapFree (lt : X → X → Prop) (lower : Bool) (t e obstruction : X) : Prop :=
  if lower then ¬ (lt e obstruction ∧ ¬ lt t obstruction)
  else ¬ (lt obstruction e ∧ ¬ lt obstruction t)

private def extreme (lt : X → X → Prop) (lower : Bool) (x y z e : X) : Prop :=
  (e = x ∨ e = y ∨ e = z) ∧
    if lower then ¬ lt x e ∧ ¬ lt y e ∧ ¬ lt z e
    else ¬ lt e x ∧ ¬ lt e y ∧ ¬ lt e z

private def checks (L : Layout k r) (lt : X → X → Prop)
    (v : Fin (3 * (r + 1)) → X) (p l h : Mark k) : Prop :=
  (∀ i, extreme lt true (v (cell center (L.value i)))
      (v (cell leftChild (L.lower i))) (v (cell rightChild (L.lower i))) (v (cell center (L.lower i)))) ∧
  (∀ i, extreme lt false (v (cell center (L.value i)))
      (v (cell leftChild (L.upper i))) (v (cell rightChild (L.upper i))) (v (cell center (L.upper i)))) ∧
  (l.start = true ∨ h.start = true) ∧
  (l.start = true ∧ h.start = true → v (target center) = v (cell center (L.value (axis p.tag)))) ∧
  (∀ (b : Fin 3), b ≠ center →
    let m := if b = leftChild then l else h
    if m.start then
      m.tag = next p.tag ∧ ∀ i : Fin r, ∀ c : Fin 3, (c = b ∨ c = center) →
        GapFree lt (decide (m.tag.val < k)) (v (target b)) (v (cell b (extremum L m.tag)))
          (v (cell c i))
    else m.tag = p.tag ∧ v (target b) = v (target center))

private instance [DecidableEq X] (lt : X → X → Prop) [DecidableRel lt]
    (d : Bool) (t e x : X) : Decidable (GapFree lt d t e x) := by
  unfold GapFree
  infer_instance

private instance [DecidableEq X] (lt : X → X → Prop) [DecidableRel lt]
    (d : Bool) (x y z e : X) : Decidable (extreme lt d x y z e) := by
  unfold extreme
  infer_instance

private instance [DecidableEq X] (lt : X → X → Prop) [DecidableRel lt]
    (L : Layout k r) (v : Fin (3 * (r + 1)) → X) (p l h : Mark k) :
    Decidable (checks L lt v p l h) := by
  unfold checks
  infer_instance

private def rootCheck (L : Layout k r) (lt : X → X → Prop)
    (v : Fin (r + 1) → X) (m : Mark k) : Prop :=
  m.start = true ∧ m.tag.val = 0 ∧ ∀ i : Fin r,
    GapFree lt (decide (m.tag.val < k)) (v (Fin.last r))
      (v ((extremum L m.tag).castAdd 1)) (v (i.castAdd 1))

private instance [DecidableEq X] (lt : X → X → Prop) [DecidableRel lt]
    (L : Layout k r) (v : Fin (r + 1) → X) (m : Mark k) :
    Decidable (rootCheck L lt v m) := by
  unfold rootCheck
  infer_instance

private def roots (marks : Node → Mark k) : Prop :=
  ∀ (π : Nat → Bool) (n : Nat), ∃ m, n ≤ m ∧ (marks (branchPrefix π m)).start = true

/-- Local recurrence, finite cyclic witness paths and their boundary gap tests.
The last component of each node's valuation is the auxiliary path target. -/
def HasCertificate (L : Layout k r) (v : Node → Fin (r + 1) → List Bool)
    (marks : Node → Mark k) : Prop :=
  rootCheck L treeLt (v []) (marks []) ∧
  (∀ u, checks L treeLt (combine3 (v u) (v (u ++ [false])) (v (u ++ [true])))
    (marks u) (marks (u ++ [false])) (marks (u ++ [true]))) ∧
  roots marks

/-- Compile the full-subtree extremum certificate tests into local register comparisons.
The original automaton and its acceptance conditions are checked as part of the product. -/
def compile (L : Layout k r) (A : GenTreeRegAuto s (r + 1) d) :
    GenTreeRegAuto (s * (2 * k * 2)) (r + 1) (d + 1) where
  init z J :=
    A.init (state z) J &&
      decide (rootCheck L (fun a b => a.val < b.val) (rankOfCode (r + 1) J) (mark z))
  trans z zL zR J :=
    A.trans (state z) (state zL) (state zR) J &&
      decide (checks L (fun a b => a.val < b.val) (rankOfCode (3 * (r + 1)) J)
        (mark z) (mark zL) (mark zR))
  accepts i z J :=
    if h : i.val < d then A.accepts ⟨i.val, h⟩ (state z) J else (mark z).start

private theorem rootCheck_orderType (L : Layout k r) (v : Fin (r + 1) → List Bool)
    (m : Mark k) :
    rootCheck L (fun a b => a.val < b.val) (rankOfCode _ (orderType _ v)) m ↔
      rootCheck L treeLt v m := by
  simp only [rootCheck, GapFree, rankOfCode_orderType_lt_iff]

private theorem checks_orderType (L : Layout k r) (v : Fin (3 * (r + 1)) → List Bool)
    (p l h : Mark k) :
    checks L (fun a b => a.val < b.val) (rankOfCode _ (orderType _ v)) p l h ↔
      checks L treeLt v p l h := by
  simp only [checks, GapFree, extreme, rankOfCode_orderType_eq_iff,
    rankOfCode_orderType_lt_iff]

/-- The compiler's accepting runs are exactly the locally checked, Büchi-certified pre-runs. -/
theorem compile_nonempty_iff (L : Layout k r) (A : GenTreeRegAuto s (r + 1) d) :
    (compile L A).Nonempty ↔
    ∃ (q : Node → Fin s) (v : Node → Fin (r + 1) → List Bool) (marks : Node → Mark k),
      A.ValidRun q v ∧ A.GenBuchiAccepts q v ∧ HasCertificate L v marks := by
  constructor
  · rintro ⟨z, v, ⟨hi, ht⟩, hb⟩
    simp only [compile, Bool.and_eq_true, decide_eq_true_eq, rootCheck_orderType] at hi
    simp only [compile, Bool.and_eq_true, decide_eq_true_eq, checks_orderType] at ht
    refine ⟨fun u => state (z u), v, fun u => mark (z u), ⟨hi.1, fun u => (ht u).1⟩,
      ?_, hi.2, fun u => (ht u).2, ?_⟩
    · intro π i n
      obtain ⟨m, hnm, hm⟩ := hb π (i.castAdd 1) n
      exact ⟨m, hnm, by simpa [compile, i.isLt] using hm⟩
    · intro π n
      obtain ⟨m, hnm, hm⟩ := hb π (Fin.last d) n
      exact ⟨m, hnm, by simpa [compile] using hm⟩
  · rintro ⟨q, v, marks, ⟨hi, ht⟩, hb, hr, hc, hs⟩
    refine ⟨fun u => pack (q u) (marks u), v, ⟨?_, ?_⟩, ?_⟩
    · simpa only [compile, state_pack, mark_pack, Bool.and_eq_true, decide_eq_true_eq,
        rootCheck_orderType] using And.intro hi hr
    · intro u
      simpa only [compile, state_pack, mark_pack, Bool.and_eq_true, decide_eq_true_eq,
        checks_orderType] using And.intro (ht u) (hc u)
    · intro π i n
      by_cases hid : i.val < d
      · obtain ⟨m, hnm, hm⟩ := hb π ⟨i.val, hid⟩ n
        exact ⟨m, hnm, by simpa [compile, hid, state_pack] using hm⟩
      · obtain ⟨m, hnm, hm⟩ := hs π n
        exact ⟨m, hnm, by simpa [compile, hid, mark_pack] using hm⟩

/-- Executable emptiness test for the pre-run certificate conditions. -/
def isNonempty (L : Layout k r) (A : GenTreeRegAuto s (r + 1) d) : Bool :=
  genTreeRegIsNonempty (compile L A)

theorem isNonempty_iff (L : Layout k r) (A : GenTreeRegAuto s (r + 1) d) :
    isNonempty L A = true ↔
    ∃ (q : Node → Fin s) (v : Node → Fin (r + 1) → List Bool) (marks : Node → Mark k),
      A.ValidRun q v ∧ A.GenBuchiAccepts q v ∧ HasCertificate L v marks :=
  (genTreeRegIsNonempty_iff _).trans (compile_nonempty_iff L A)

private def continuation (marks : Node → Mark k) (u : Node) : AttainDir :=
  if (marks (u ++ [false])).start then
    if (marks (u ++ [true])).start then .here else .right
  else .left

private theorem continuation_break (marks : Node → Mark k) (u : Node) (b : Bool)
    (hstart : (marks (u ++ [b])).start = true) :
    followsDir (continuation marks u) b = false := by
  cases b
  · simp only [continuation, hstart, ite_true]
    split <;> rfl
  · simp only [continuation, hstart, ite_true]
    split <;> rfl

/-- The path target at every node is realized by a register at a finite descendant.
This decodes the Büchi path condition using the existing terminating-pointer theorem. -/
theorem HasCertificate.exists_tagged_target {L : Layout k r} {v : Node → Fin (r + 1) → List Bool}
    {marks : Node → Mark k} (h : HasCertificate L v marks) (u : Node) :
    ∃ w, InSubtree w u ∧ (marks w).tag = (marks u).tag ∧
      v w ((L.value (axis (marks w).tag)).castAdd 1) = v u (Fin.last r) := by
  let value (w : Node) := ((marks w).tag, v w ((L.value (axis (marks w).tag)).castAdd 1))
  let stored (w : Node) := ((marks w).tag, v w (Fin.last r))
  have hvalid : LocalAttainValid value stored (fun _ => true) (fun _ => true)
      (continuation marks) := by
    intro n
    have hn := (h.2.1 n).2.2
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    cases hleft : (marks (n ++ [false])).start
    · have hlink := hn.2.2 leftChild (by decide)
      simp only [ite_true, hleft, Bool.false_eq_true, ite_false,
        target, combine3_block0, combine3_block1] at hlink
      have he : stored (n ++ [false]) = stored n := Prod.ext hlink.1 hlink.2
      exact Or.inr (Or.inl ⟨by simp [continuation, hleft], rfl, he⟩)
    · cases hright : (marks (n ++ [true])).start
      · have hlink := hn.2.2 rightChild (by decide)
        simp only [ite_eq_right (show rightChild ≠ leftChild by decide), hright, Bool.false_eq_true,
          ite_false, target, combine3_block0, combine3_block2] at hlink
        have he : stored (n ++ [true]) = stored n := Prod.ext hlink.1 hlink.2
        exact Or.inr (Or.inr ⟨by simp [continuation, hleft, hright], rfl, he⟩)
      · have he := hn.2.1 ⟨hleft, hright⟩
        exact Or.inl ⟨by simp [continuation, hleft, hright], rfl,
          Prod.ext rfl (by simpa only [cell, target, combine3_block0] using he.symm)⟩
  have hbuchi : AttainBuchi (continuation marks) := by
    intro π depth
    obtain ⟨m, hm, hstart⟩ := h.2.2 π (depth + 1)
    cases m with
    | zero => omega
    | succ j =>
      exact ⟨j, by omega, continuation_break marks (branchPrefix π j) (π j) hstart⟩
  obtain ⟨w, _, hw⟩ := attainment_buchi_sound value stored (fun _ => true)
    (fun _ => true) (continuation marks) hvalid hbuchi u rfl
  exact ⟨u ++ w, ⟨w, rfl⟩, congrArg Prod.fst hw, congrArg Prod.snd hw⟩

theorem HasCertificate.exists_target {L : Layout k r} {v : Node → Fin (r + 1) → List Bool}
    {marks : Node → Mark k} (h : HasCertificate L v marks) (u : Node) :
    ∃ w, InSubtree w u ∧
      v w ((L.value (axis (marks w).tag)).castAdd 1) = v u (Fin.last r) := by
  obtain ⟨w, hw, _, hv⟩ := h.exists_tagged_target u
  exact ⟨w, hw, hv⟩

private def projectJointIdx (u : Fin (3 * r)) : Fin (3 * (r + 1)) :=
  if h₀ : u.val < r then cell center ⟨u.val, h₀⟩
  else if h₁ : u.val < 2 * r then cell leftChild ⟨u.val - r, by omega⟩
  else cell rightChild ⟨u.val - 2 * r, by have := u.isLt; omega⟩

/-- Forget the last (auxiliary) register at a node. -/
def data (v : Node → Fin (r + 1) → List Bool) : Node → Fin r → List Bool :=
  fun u i => v u (i.castAdd 1)

private theorem combine3_project (v₀ v₁ v₂ : Fin (r + 1) → List Bool)
    (u : Fin (3 * r)) :
    combine3 v₀ v₁ v₂ (projectJointIdx u) =
      combine3 (fun i => v₀ (i.castAdd 1)) (fun i => v₁ (i.castAdd 1))
        (fun i => v₂ (i.castAdd 1)) u := by
  by_cases h₀ : u.val < r
  · simp only [projectJointIdx, dite_eq_left h₀, cell]
    rw [combine3_block0 v₀ v₁ v₂ (Fin.castAdd 1 ⟨u.val, h₀⟩)]
    simp only [combine3, dite_eq_left h₀]
  · by_cases h₁ : u.val < 2 * r
    · simp only [projectJointIdx, dite_eq_right h₀, dite_eq_left h₁, cell]
      rw [combine3_block1 v₀ v₁ v₂ (Fin.castAdd 1 ⟨u.val - r, by omega⟩)]
      simp only [combine3, dite_eq_right h₀, dite_eq_left h₁]
    · simp only [projectJointIdx, dite_eq_right h₀, dite_eq_right h₁, cell]
      rw [combine3_block2 v₀ v₁ v₂ (Fin.castAdd 1 ⟨u.val - 2 * r, by have := u.isLt; omega⟩)]
      simp only [combine3, dite_eq_right h₀, dite_eq_right h₁]

/-- Equip an automaton with an auxiliary register that its own tests ignore. -/
def lift (A : GenTreeRegAuto s r d) : GenTreeRegAuto s (r + 1) d where
  init q J := A.init q (projectOrderType (fun i : Fin r => i.castAdd 1) J)
  trans q l h J := A.trans q l h (projectOrderType projectJointIdx J)
  accepts i q J := A.accepts i q (projectOrderType (fun j : Fin r => j.castAdd 1) J)

theorem lift_validRun (A : GenTreeRegAuto s r d) (q : Node → Fin s)
    (v : Node → Fin (r + 1) → List Bool) :
    (lift A).ValidRun q v ↔ A.ValidRun q (data v) := by
  simp only [GenTreeRegAuto.ValidRun, lift, projectOrderType_orderType]
  simp only [combine3_project]
  rfl

theorem lift_accepts (A : GenTreeRegAuto s r d) (q : Node → Fin s)
    (v : Node → Fin (r + 1) → List Bool) :
    (lift A).GenBuchiAccepts q v ↔ A.GenBuchiAccepts q (data v) := by
  simp only [GenTreeRegAuto.GenBuchiAccepts, lift, projectOrderType_orderType]
  rfl

/-- Exact decision equivalence for an original automaton and its pre-run certificate. -/
theorem isNonempty_lift_iff (L : Layout k r) (A : GenTreeRegAuto s r d) :
    isNonempty L (lift A) = true ↔
    ∃ (q : Node → Fin s) (v : Node → Fin (r + 1) → List Bool) (marks : Node → Mark k),
      A.ValidRun q (data v) ∧ A.GenBuchiAccepts q (data v) ∧ HasCertificate L v marks := by
  simp only [isNonempty_iff, lift_validRun, lift_accepts]

section ExactExtrema

open OrbitPairs

variable {X : Type} (O : AxisOrder X)

private def reverseOrder : AxisOrder X where
  lt x y := O.lt y x
  irrefl := O.irrefl
  trans h₁ h₂ := O.trans h₂ h₁
  total x y := by
    rcases O.total y x with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- A realization of a supremum meets every finite group of strict lower bounds
on that supremum at one actual descendant. -/
theorem exists_supWitness (val : Node → X) {v : Node} {sup : X}
    (hex : IsSubtreeSup O val v sup) (obstructions : List X) :
    ∃ u, InSubtree u v ∧ ∀ c ∈ obstructions, GapFree O.lt false (val u) sup c := by
  classical
  induction obstructions with
  | nil => exact ⟨v, ⟨[], by simp⟩, by simp⟩
  | cons c cs ih =>
    obtain ⟨u, huv, hu⟩ := ih
    by_cases hc : O.lt c sup
    · have h : ∃ w, InSubtree w v ∧ O.lt c (val w) := by
        apply Classical.byContradiction
        intro h
        have hub : ∀ w, InSubtree w v → O.le (val w) c := by
          intro w hw
          rcases O.total (val w) c with he | hl | hr
          · exact Or.inl he
          · exact Or.inr hl
          · exact False.elim (h ⟨w, hw, hr⟩)
        rcases hex.2 c hub with he | hl
        · exact O.irrefl _ (he ▸ hc)
        · exact O.irrefl _ (O.trans hl hc)
      obtain ⟨w, hwv, hw⟩ := h
      rcases O.le_total (val w) (val u) with hwu | huw
      · refine ⟨u, huv, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with hx | hx
        · subst x
          exact fun h => h.2 (O.lt_of_lt_le hw hwu)
        · exact hu x hx
      · refine ⟨w, hwv, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with hx | hx
        · subst x
          exact fun h => h.2 hw
        · exact fun h => hu x hx ⟨h.1, fun hxu => h.2 (O.lt_of_lt_le hxu huw)⟩
    · refine ⟨u, huv, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with hx | hx
      · subst x
        exact fun h => hc h.1
      · exact hu x hx

/-- The dual gap test for an exact infimum. -/
theorem exists_infWitness (val : Node → X) {v : Node} {inf : X}
    (hex : IsSubtreeSup (reverseOrder O) val v inf) (obstructions : List X) :
    ∃ u, InSubtree u v ∧ ∀ c ∈ obstructions, GapFree O.lt true (val u) inf c :=
  exists_supWitness (reverseOrder O) val hex obstructions

private theorem not_lt_trans {a b c : Node}
    (hab : ¬ treeLt b a) (hbc : ¬ treeLt c b) : ¬ treeLt c a := by
  rcases treeLt_total a b with h | h | h
  · simpa only [h] using hbc
  · exact fun hca => hbc (treeLt_trans hca h)
  · exact (hab h).elim

/-- Every certified claim bounds all actual values in its subtree.
Leastness of the upper bound and greatestness of the lower bound require
the separate realization argument for the full witness certificate. -/
theorem HasCertificate.subtreeBounds {L : Layout k r} {v : Node → Fin (r + 1) → List Bool}
    {marks : Node → Mark k} (h : HasCertificate L v marks) (i : Fin k)
    {u n : Node} (hun : InSubtree u n) :
    ¬ treeLt (data v u (L.value i)) (data v n (L.lower i)) ∧
    ¬ treeLt (data v n (L.upper i)) (data v u (L.value i)) := by
  obtain ⟨w, rfl⟩ := hun
  induction w generalizing n with
  | nil =>
    have hlow := ((h.2.1 n).1 i).2.1
    have hhigh := ((h.2.1 n).2.1 i).2.1
    simpa only [List.append_nil, data, cell, combine3_block0] using And.intro hlow hhigh
  | cons b w ih =>
    have hstep := ih (n := n ++ [b])
    simp only [List.append_assoc, List.singleton_append] at hstep
    have hlow := ((h.2.1 n).1 i).2.2
    have hhigh := ((h.2.1 n).2.1 i).2.2
    cases b
    · have ha : ¬ treeLt (data v (n ++ [false]) (L.lower i)) (data v n (L.lower i)) := by
        simpa only [data, cell, combine3_block0, combine3_block1] using hlow.1
      have hb : ¬ treeLt (data v n (L.upper i)) (data v (n ++ [false]) (L.upper i)) := by
        simpa only [data, cell, combine3_block0, combine3_block1] using hhigh.1
      exact ⟨not_lt_trans ha hstep.1, not_lt_trans hstep.2 hb⟩
    · have ha : ¬ treeLt (data v (n ++ [true]) (L.lower i)) (data v n (L.lower i)) := by
        simpa only [data, cell, combine3_block0, combine3_block2] using hlow.2
      have hb : ¬ treeLt (data v n (L.upper i)) (data v (n ++ [true]) (L.upper i)) := by
        simpa only [data, cell, combine3_block0, combine3_block2] using hhigh.2
      exact ⟨not_lt_trans ha hstep.1, not_lt_trans hstep.2 hb⟩

private theorem axis_le_trans {a b c : X} (h : O.le a b) (h' : O.le b c) : O.le a c :=
  h.elim (fun e => e ▸ h') (fun hl => Or.inr (O.lt_of_lt_le hl h'))

private theorem local_maximum (v : Node → X) (sup : Node → X)
    (hex : ∀ u, IsSubtreeSup O v u (sup u)) (n : Node) :
    extreme O.lt false (v n) (sup (n ++ [false])) (sup (n ++ [true])) (sup n) := by
  let l := n ++ [false]
  let r := n ++ [true]
  let m := O.high (v n) (O.high (sup l) (sup r))
  have hv : O.le (v n) (sup n) := (hex n).1 n ⟨[], by simp⟩
  have childBound (b : Bool) : O.le (sup (n ++ [b])) (sup n) := by
    apply (hex (n ++ [b])).2
    rintro u ⟨w, rfl⟩
    exact (hex n).1 _ ⟨b :: w, by simp [List.append_assoc]⟩
  have hm : sup n = m := by
    apply O.le_antisymm
    · apply (hex n).2
      rintro u ⟨w, rfl⟩
      cases w with
      | nil => simpa only [List.append_nil] using O.left_le_high (v n) (O.high (sup l) (sup r))
      | cons b w =>
        have hw : InSubtree (n ++ b :: w) (n ++ [b]) :=
          ⟨w, by simp [List.append_assoc]⟩
        apply axis_le_trans O ((hex (n ++ [b])).1 _ hw)
        cases b
        · exact axis_le_trans O (O.left_le_high (sup l) (sup r)) (O.right_le_high _ _)
        · exact axis_le_trans O (O.right_le_high (sup l) (sup r)) (O.right_le_high _ _)
    · exact O.high_select (P := fun x => O.le x (sup n)) hv
        (O.high_select (P := fun x => O.le x (sup n)) (childBound false) (childBound true))
  refine ⟨?_, ?_⟩
  · rw [hm]
    let P : X → Prop := fun x => x = v n ∨ x = sup l ∨ x = sup r
    exact O.high_select (P := P) (Or.inl rfl)
      (O.high_select (P := P) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
  · exact ⟨fun h => O.irrefl _ (O.lt_of_le_lt hv h),
      fun h => O.irrefl _ (O.lt_of_le_lt (childBound false) h),
      fun h => O.irrefl _ (O.lt_of_le_lt (childBound true) h)⟩

/-- The supplied registers give the exact extrema over each full descendant subtree. -/
def Exact (L : Layout k r) (v : Node → Fin r → List Bool) : Prop :=
  ∀ (i : Fin k) (n : Node),
    IsSubtreeSup treeAxisOrder (fun u => v u (L.value i)) n (v n (L.upper i)) ∧
    IsSubtreeSup (reverseOrder treeAxisOrder) (fun u => v u (L.value i)) n (v n (L.lower i))

private def parent (u : Node) : Node := u.take (u.length - 1)

@[simp] private theorem parent_child (u : Node) (b : Bool) : parent (u ++ [b]) = u := by
  simp only [parent, List.length_append, List.length_singleton, Nat.add_sub_cancel]
  rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]

private theorem choose_gap (L : Layout k r) (v : Node → Fin r → List Bool)
    (hex : Exact L v) (n : Node) (i : Fin (2 * k)) :
    ∃ w : Node, ∀ j : Fin r, ∀ u, (u = n ∨ u = parent n) →
      GapFree treeLt (decide (i.val < k)) (v (n ++ w) (L.value (axis i)))
        (v n (extremum L i)) (v u j) := by
  let values (u : Node) := (List.finRange r).map (v u)
  let obstacles := values n ++ values (parent n)
  have hmem (j : Fin r) (u : Node) (hu : u = n ∨ u = parent n) : v u j ∈ obstacles := by
    rcases hu with rfl | rfl
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  by_cases e : i.val < k
  · obtain ⟨u, ⟨w, rfl⟩, hw⟩ := exists_infWitness treeAxisOrder (fun x => v x (L.value (axis i)))
      (hex (axis i) n).2 obstacles
    exact ⟨w, fun j x hx => by simpa [extremum, e, treeAxisOrder] using hw (v x j) (hmem j x hx)⟩
  · obtain ⟨u, ⟨w, rfl⟩, hw⟩ := exists_supWitness treeAxisOrder (fun x => v x (L.value (axis i)))
      (hex (axis i) n).1 obstacles
    exact ⟨w, fun j x hx => by simpa [extremum, e, treeAxisOrder] using hw (v x j) (hmem j x hx)⟩

end ExactExtrema

section WitnessPaths

/-- The remaining edges of the current path are stored as a finite list. -/
private structure Visit (k : Nat) where
  mark : Mark k
  remaining : Node

private def arrive (choosePath : Node → Fin (2 * k) → Node) (u : Node)
    (m : Visit k) (b : Bool) : Visit k :=
  if m.remaining.head? = some b then ⟨⟨m.mark.tag, false⟩, m.remaining.tail⟩
  else ⟨⟨next m.mark.tag, true⟩, choosePath (u ++ [b]) (next m.mark.tag)⟩

private def visitRev (choosePath : Node → Fin (2 * k) → Node)
    (first : Fin (2 * k)) : Node → Visit k
  | [] => ⟨⟨first, true⟩, choosePath [] first⟩
  | b :: rest => arrive choosePath rest.reverse (visitRev choosePath first rest) b

private def visit (choosePath : Node → Fin (2 * k) → Node)
    (first : Fin (2 * k)) (u : Node) : Visit k :=
  visitRev choosePath first u.reverse

private theorem visit_child (choosePath : Node → Fin (2 * k) → Node)
    (first : Fin (2 * k)) (u : Node) (b : Bool) :
    visit choosePath first (u ++ [b]) = arrive choosePath u (visit choosePath first u) b := by
  simp [visit, List.reverse_append, visitRev]

private theorem visit_ends (choosePath : Node → Fin (2 * k) → Node)
    (first : Fin (2 * k)) (u : Node) :
    ((visit choosePath first (u ++ [false])).mark.start = true ∨
       (visit choosePath first (u ++ [true])).mark.start = true) ∧
    (((visit choosePath first (u ++ [false])).mark.start = true ∧
       (visit choosePath first (u ++ [true])).mark.start = true) →
      (visit choosePath first u).remaining = []) := by
  simp only [visit_child, arrive]
  cases h : (visit choosePath first u).remaining with
  | nil => simp
  | cons b bs => cases b <;> simp

private theorem visit_on_path (choosePath : Node → Fin (2 * k) → Node)
    (first : Fin (2 * k)) (u : Node) (b : Bool)
    (h : (visit choosePath first (u ++ [b])).mark.start = false) :
    (visit choosePath first (u ++ [b])).mark.tag = (visit choosePath first u).mark.tag ∧
      (visit choosePath first u).remaining = b :: (visit choosePath first (u ++ [b])).remaining := by
  rw [visit_child] at h ⊢
  unfold arrive at h ⊢
  split at h <;> rename_i hb
  · rw [ite_eq_left hb]
    cases hc : (visit choosePath first u).remaining with
    | nil => simp [hc] at hb
    | cons c cs => simpa [hc] using hb
  · contradiction

private theorem visit_new_path (choosePath : Node → Fin (2 * k) → Node)
    (first : Fin (2 * k)) (u : Node) (b : Bool)
    (h : (visit choosePath first (u ++ [b])).mark.start = true) :
    (visit choosePath first (u ++ [b])).mark.tag = next (visit choosePath first u).mark.tag ∧
      (visit choosePath first (u ++ [b])).remaining =
        choosePath (u ++ [b]) (next (visit choosePath first u).mark.tag) := by
  rw [visit_child] at h ⊢
  unfold arrive at h ⊢
  split at h <;> rename_i hb
  · contradiction
  · simp [hb]

private theorem visit_roots (choosePath : Node → Fin (2 * k) → Node)
    (first : Fin (2 * k)) : roots (fun u => (visit choosePath first u).mark) := by
  intro π n
  apply Classical.byContradiction
  intro h
  let len (i : Nat) := (visit choosePath first (branchPrefix π i)).remaining.length
  have hlen : ∀ j, len (n + j) + j = len n := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hno : (visit choosePath first (branchPrefix π (n + j + 1))).mark.start = false := by
        cases he : (visit choosePath first (branchPrefix π (n + j + 1))).mark.start
        · rfl
        · exact (h ⟨n + j + 1, by omega, he⟩).elim
      rw [branchPrefix] at hno
      have hw := (visit_on_path choosePath first (branchPrefix π (n + j)) (π (n + j)) hno).2
      have he : len (n + j) = len (n + j + 1) + 1 := by
        have hwlen := congrArg List.length hw
        simpa only [len, branchPrefix, List.length_cons] using hwlen
      simpa only [← Nat.add_assoc] using
        (show len (n + j + 1) + (j + 1) = len n by omega)
  have := hlen (len n + 1)
  omega

/-- Exact full-subtree extrema admit a certificate, by choosing a finite witness
path whenever the previous path leaves a child uncovered. -/
theorem exact_hasCertificate (L : Layout k r) (base : Node → Fin r → List Bool)
    (hk : 0 < k) (hex : Exact L base) :
    ∃ (v : Node → Fin (r + 1) → List Bool) (marks : Node → Mark k),
      data v = base ∧ HasCertificate L v marks := by
  classical
  let choose (n : Node) (i : Fin (2 * k)) := Classical.choose (choose_gap L base hex n i)
  have chosen (n : Node) (i : Fin (2 * k)) := Classical.choose_spec (choose_gap L base hex n i)
  let first : Fin (2 * k) := ⟨0, by omega⟩
  let path := visit choose first
  let marks (n : Node) := (path n).mark
  let witness (n : Node) := base (n ++ (path n).remaining) (L.value (axis (marks n).tag))
  let v (n : Node) : Fin (r + 1) → List Bool := Fin.lastCases (witness n) (base n)
  have hv (n : Node) (i : Fin r) : v n (i.castAdd 1) = base n i := Fin.lastCases_castSucc ..
  have hw (n : Node) : v n (Fin.last r) = witness n := Fin.lastCases_last ..
  have hstep (n : Node) (b : Bool) :
      let m := marks (n ++ [b])
      if m.start then m.tag = next (marks n).tag ∧
        ∀ i u, (u = n ++ [b] ∨ u = n) →
          GapFree treeLt (decide (m.tag.val < k)) (witness (n ++ [b]))
            (base (n ++ [b]) (extremum L m.tag)) (base u i)
      else m.tag = (marks n).tag ∧ witness (n ++ [b]) = witness n := by
    dsimp only
    cases hb : (marks (n ++ [b])).start
    · simp only [Bool.false_eq_true, ite_false]
      obtain ⟨ht, hp⟩ := visit_on_path choose first n b hb
      refine ⟨ht, ?_⟩
      change base ((n ++ [b]) ++ (path (n ++ [b])).remaining) (L.value (axis (marks (n ++ [b])).tag)) =
        base (n ++ (path n).remaining) (L.value (axis (marks n).tag))
      rw [ht, hp, List.append_assoc]
      rfl
    · simp only [ite_true]
      obtain ⟨ht, hp⟩ := visit_new_path choose first n b hb
      refine ⟨ht, fun i u hu => ?_⟩
      have hpar : u = n ++ [b] ∨ u = parent (n ++ [b]) := by simpa using hu
      have hc := chosen (n ++ [b]) (next (marks n).tag) i u hpar
      change GapFree treeLt (decide ((marks (n ++ [b])).tag.val < k))
        (base ((n ++ [b]) ++ (path (n ++ [b])).remaining) (L.value (axis (marks (n ++ [b])).tag)))
        (base (n ++ [b]) (extremum L (marks (n ++ [b])).tag)) (base u i)
      rw [ht, hp]
      exact hc
  refine ⟨v, marks, ?_, ?_, ?_, visit_roots choose first⟩
  · funext n i
    exact hv n i
  · refine ⟨rfl, rfl, fun i => ?_⟩
    simpa only [hv, hw, witness, marks, path, visit, List.reverse_nil, visitRev, choose] using
      chosen [] first i [] (Or.inl rfl)
  · intro n
    have hend := visit_ends choose first n
    refine ⟨?_, ?_, hend.1, ?_, ?_⟩
    · intro i
      simpa only [cell, combine3_block0, combine3_block1, combine3_block2, hv, extreme,
        Bool.false_eq_true, ite_true, ite_false, reverseOrder, treeAxisOrder] using
        local_maximum (reverseOrder treeAxisOrder) (fun u => base u (L.value i))
          (fun u => base u (L.lower i)) (fun u => (hex i u).2) n
    · intro i
      simpa only [cell, combine3_block0, combine3_block1, combine3_block2, hv, extreme,
        Bool.false_eq_true, ite_true, ite_false, reverseOrder, treeAxisOrder] using
        local_maximum treeAxisOrder (fun u => base u (L.value i))
          (fun u => base u (L.upper i)) (fun u => (hex i u).1) n
    · intro h
      have hn : (path n).remaining = [] := hend.2 h
      simp only [cell, target, combine3_block0, hv, hw, witness, hn, List.append_nil]
    · intro b hb
      have hcase : b = leftChild ∨ b = rightChild := by
        have h0 : b.val ≠ 0 := fun e => hb (Fin.ext e)
        have hi := b.isLt
        rcases (show b.val = 1 ∨ b.val = 2 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hcase with rfl | rfl
      · simp only [ite_true]
        cases hs : (marks (n ++ [false])).start
        · simpa only [hs, Bool.false_eq_true, ite_false, target, combine3_block0, combine3_block1, hw]
            using hstep n false
        · simp only [ite_true]
          have he := hstep n false
          simp only [hs, ite_true] at he
          refine ⟨he.1, fun i c hc => ?_⟩
          rcases hc with rfl | rfl
          · simpa only [target, cell, combine3_block1, hv, hw] using
              he.2 i (n ++ [false]) (Or.inl rfl)
          · simpa only [target, cell, combine3_block1, combine3_block0, hv, hw] using
              he.2 i n (Or.inr rfl)
      · simp only [ite_eq_right (show rightChild ≠ leftChild by decide)]
        cases hs : (marks (n ++ [true])).start
        · simpa only [hs, Bool.false_eq_true, ite_false, target, combine3_block0, combine3_block2, hw]
            using hstep n true
        · simp only [ite_true]
          have he := hstep n true
          simp only [hs, ite_true] at he
          refine ⟨he.1, fun i c hc => ?_⟩
          rcases hc with rfl | rfl
          · simpa only [target, cell, combine3_block2, hv, hw] using
              he.2 i (n ++ [true]) (Or.inl rfl)
          · simpa only [target, cell, combine3_block2, combine3_block0, hv, hw] using
              he.2 i n (Or.inr rfl)

/-- Any accepting run that already has exact extrema passes the compiled emptiness test. -/
theorem accepts_of_exact (L : Layout k r) (A : GenTreeRegAuto s r d) (hk : 0 < k)
    {q : Node → Fin s} {v : Node → Fin r → List Bool}
    (hr : A.ValidRun q v) (ha : A.GenBuchiAccepts q v) (hex : Exact L v) :
    isNonempty L (lift A) = true := by
  obtain ⟨w, marks, hdata, hc⟩ := exact_hasCertificate L v hk hex
  refine (isNonempty_lift_iff L A).mpr ⟨q, w, marks, ?_, ?_, hc⟩
  · rw [hdata]; exact hr
  · rw [hdata]; exact ha

end WitnessPaths


section Rescaling

open CutOrbits OrbitPairs

private theorem before_included_iff (a b : Node) :
    Reconstruction.Included (TreeCut.before a).1 (TreeCut.before b).1 ↔ a = b ∨ treeLt a b := by
  constructor
  · intro h
    rcases treeLt_total a b with he | hl | hg
    · exact Or.inl he
    · exact Or.inr hl
    · exact (treeLt_irrefl b (h hg)).elim
  · rintro (rfl | hl)
    · exact fun {_} h => h
    · exact fun {_} h => treeLt_trans h hl

private theorem before_not_adjacent (a b : Node) :
    ¬ treeCutOrder.Gap .adjacent (TreeCut.before a) (TreeCut.before b) := by
  intro h
  obtain ⟨p, _, he⟩ := treeCut_adjacent_iff.mp h
  exact treeCut_before_ne_through b p he

private theorem exists_aut_of_orderType {m : Nat} (x y : Fin m → Node)
    (h : ∀ i j, treeLt (x i) (x j) ↔ treeLt (y i) (y j)) :
    ∃ φ : OrderAuto, ∀ i, φ.toFun (x i) = y i := by
  have he (i j : Fin m) : x i = x j ↔ y i = y j := by
    constructor
    · intro hij
      rcases treeLt_total (y i) (y j) with he | hl | hg
      · exact he
      · exact (treeLt_irrefl _ (hij ▸ (h i j).mpr hl)).elim
      · exact (treeLt_irrefl _ (hij ▸ (h j i).mpr hg)).elim
    · intro hij
      rcases treeLt_total (x i) (x j) with he | hl | hg
      · exact he
      · exact (treeLt_irrefl _ (hij ▸ (h i j).mp hl)).elim
      · exact (treeLt_irrefl _ (hij ▸ (h j i).mp hg)).elim
  have hc : SameCutTuple (fun i => TreeCut.before (x i)) (fun i => TreeCut.before (y i)) := by
    constructor
    · intro i j
      exact (before_included_iff ..).trans ((or_congr (he i j) (h i j)).trans (before_included_iff ..).symm)
    · intro i
      rw [(cutKindOf_eq_iff (k := .beforePoint) (C := TreeCut.before (x i))).mpr ⟨x i, rfl⟩,
        (cutKindOf_eq_iff (k := .beforePoint) (C := TreeCut.before (y i))).mpr ⟨y i, rfl⟩]
    · intro i j
      exact ⟨fun h => (before_not_adjacent _ _ h).elim, fun h => (before_not_adjacent _ _ h).elim⟩
  obtain ⟨φ, hf⟩ := exists_aut_of_sameCutTuple hc
  exact ⟨φ, fun i => treeCut_before_inj ((φ.actCut_before _).symm.trans (hf i))⟩

private theorem exists_aut_move (fixed : List Node) (a b : Node)
    (h₁ : ∀ c ∈ fixed, treeLt a c ↔ treeLt b c)
    (h₂ : ∀ c ∈ fixed, treeLt c a ↔ treeLt c b) :
    ∃ φ : OrderAuto, φ.toFun a = b ∧ ∀ c ∈ fixed, φ.toFun c = c := by
  let x : Fin (fixed.length + 1) → Node := Fin.lastCases a (fun i => fixed[i])
  let y : Fin (fixed.length + 1) → Node := Fin.lastCases b (fun i => fixed[i])
  obtain ⟨φ, hφ⟩ := exists_aut_of_orderType x y (by
    intro i j
    refine Fin.lastCases (motive := fun i => treeLt (x i) (x j) ↔ treeLt (y i) (y j)) ?_ ?_ i
    · refine Fin.lastCases (motive := fun j => treeLt (x (Fin.last _)) (x j) ↔
          treeLt (y (Fin.last _)) (y j)) ?_ ?_ j
      · simpa [x, y] using iff_of_false (treeLt_irrefl a) (treeLt_irrefl b)
      · intro j
        simpa [x, y] using h₁ fixed[j] (List.getElem_mem j.isLt)
    · intro i
      refine Fin.lastCases (motive := fun j => treeLt (x i.castSucc) (x j) ↔
          treeLt (y i.castSucc) (y j)) ?_ ?_ j
      · simpa [x, y] using h₂ fixed[i] (List.getElem_mem i.isLt)
      · intro j
        simp [x, y])
  refine ⟨φ, by simpa [x, y] using hφ (Fin.last _), fun c hc => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  have hf (i : Fin fixed.length) : φ.toFun fixed[i] = fixed[i] := by
    simpa only [x, y, Fin.lastCases_castSucc] using hφ i.castSucc
  exact hf ⟨j, hj⟩

private def oriented (lower : Bool) (a b : Node) : Prop :=
  if lower then treeLt b a else treeLt a b

private theorem gapFree_iff (lower : Bool) (t e c : Node) :
    GapFree treeLt lower t e c ↔ (oriented lower c e → oriented lower c t) := by
  classical
  cases lower <;> simp [GapFree, oriented]

private def directionOrder (lower : Bool) : AxisOrder Node :=
  if lower then reverseOrder treeAxisOrder else treeAxisOrder

private theorem directionOrder_lt (lower : Bool) (a b : Node) :
    (directionOrder lower).lt a b ↔ oriented lower a b := by
  cases lower <;> rfl

private theorem directionOrder_dense (lower : Bool) {a b : Node} (h : (directionOrder lower).lt a b) :
    ∃ c, (directionOrder lower).lt a c ∧ (directionOrder lower).lt c b := by
  cases lower
  · exact treeLt_dense h
  · obtain ⟨c, hc, hc'⟩ := treeLt_dense (show treeLt b a from h)
    exact ⟨c, hc', hc⟩

private theorem exists_between_finite (lower : Bool) (e t : Node)
    (ht : (directionOrder lower).lt t e) (samples : List Node) :
    ∃ s, (directionOrder lower).lt t s ∧ (directionOrder lower).lt s e ∧
      ∀ c ∈ samples, (directionOrder lower).lt c e → (directionOrder lower).lt c s := by
  classical
  let O := directionOrder lower
  induction samples with
  | nil =>
    obtain ⟨s, hs, he⟩ := directionOrder_dense lower ht
    exact ⟨s, hs, he, by simp⟩
  | cons a as ih =>
    obtain ⟨s, hts, hse, ha⟩ := ih
    by_cases h : O.lt a e
    · obtain ⟨w, hw, hwe⟩ := directionOrder_dense lower
        (O.high_select (P := fun z => O.lt z e) h hse)
      refine ⟨w, O.trans hts (O.lt_of_le_lt (O.right_le_high _ _) hw), hwe, ?_⟩
      intro x hx hxe
      rcases List.mem_cons.mp hx with rfl | hx
      · exact O.lt_of_le_lt (O.left_le_high _ _) hw
      · exact O.trans (ha x hx hxe) (O.lt_of_le_lt (O.right_le_high _ _) hw)
    · exact ⟨s, hts, hse, fun x hx hxe =>
        (List.mem_cons.mp hx).elim (fun he => (h (he ▸ hxe)).elim) (fun hm => ha x hm hxe)⟩

/-- Move a witness towards the fixed bound, past every specified point on that
side of the bound, while fixing every boundary register. -/
theorem exists_squeeze (lower : Bool) (t e : Node) (fixed samples : List Node)
    (hbound : t = e ∨ oriented lower t e)
    (hgap : ∀ c ∈ fixed, GapFree treeLt lower t e c) :
    ∃ φ : OrderAuto, φ.toFun e = e ∧ (∀ c ∈ fixed, φ.toFun c = c) ∧
      ∀ c ∈ samples, GapFree treeLt lower (φ.toFun t) e c := by
  rcases hbound with rfl | hlt
  · exact ⟨OrderAuto.id, rfl, fun _ _ => rfl, fun c _ => (gapFree_iff ..).mpr id⟩
  obtain ⟨s, hts, hse, hs⟩ := exists_between_finite lower e t
    ((directionOrder_lt ..).mpr hlt) samples
  let O := directionOrder lower
  have preserve : ∀ c ∈ e :: fixed, (O.lt t c ↔ O.lt s c) ∧ (O.lt c t ↔ O.lt c s) := by
    intro c hc
    have opposite : O.lt c t ∨ O.le e c := by
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inr (Or.inl rfl)
      · rcases O.total c e with he | hl | hg
        · exact Or.inr (Or.inl he.symm)
        · exact Or.inl ((directionOrder_lt ..).mpr ((gapFree_iff ..).mp (hgap c hc)
            ((directionOrder_lt ..).mp hl)))
        · exact Or.inr (Or.inr hg)
    rcases opposite with hl | hr
    · have hls := O.trans hl hts
      exact ⟨iff_of_false (fun h => O.irrefl _ (O.trans h hl))
        (fun h => O.irrefl _ (O.trans h hls)), iff_of_true hl hls⟩
    · have hsc := O.lt_of_lt_le hse hr
      have htc := O.trans hts hsc
      exact ⟨iff_of_true htc hsc, iff_of_false (fun h => O.irrefl _ (O.trans h htc))
        (fun h => O.irrefl _ (O.trans h hsc))⟩
  obtain ⟨φ, hφ, hf⟩ := exists_aut_move (e :: fixed) t s
    (fun c hc => by cases lower; exact (preserve c hc).1; exact (preserve c hc).2)
    (fun c hc => by cases lower; exact (preserve c hc).2; exact (preserve c hc).1)
  refine ⟨φ, hf e (by simp), fun c hc => hf c (List.mem_cons_of_mem _ hc), fun c hc => ?_⟩
  rw [hφ]
  exact (gapFree_iff ..).mpr (fun h => (directionOrder_lt ..).mp
    (hs c hc ((directionOrder_lt ..).mpr h)))

end Rescaling


section LocalRescaling

open CutOrbits OrbitPairs

private def storedTarget (v : Node → Fin (r + 1) → Node) (u : Node) : Node :=
  v u (Fin.last r)

private def taggedExtremum (L : Layout k r) (v : Node → Fin (r + 1) → Node)
    (marks : Node → Mark k) (u : Node) : Node :=
  data v u (extremum L (marks u).tag)

private def rootGap (L : Layout k r) (v : Node → Fin (r + 1) → Node)
    (marks : Node → Mark k) (u : Node) (c : Node) : Prop :=
  GapFree treeLt (decide ((marks u).tag.val < k)) (storedTarget v u)
    (taggedExtremum L v marks u) c

private structure AtNode (L : Layout k r) (v : Node → Fin (r + 1) → Node)
    (marks : Node → Mark k) (u : Node) : Prop where
  low (i : Fin k) : extreme treeLt true (data v u (L.value i))
    (data v (u ++ [false]) (L.lower i)) (data v (u ++ [true]) (L.lower i)) (data v u (L.lower i))
  high (i : Fin k) : extreme treeLt false (data v u (L.value i))
    (data v (u ++ [false]) (L.upper i)) (data v (u ++ [true]) (L.upper i)) (data v u (L.upper i))
  oneStart : (marks (u ++ [false])).start = true ∨ (marks (u ++ [true])).start = true
  endpoint : (marks (u ++ [false])).start = true ∧ (marks (u ++ [true])).start = true →
    storedTarget v u = data v u (L.value (axis (marks u).tag))
  edge (b : Bool) :
    if (marks (u ++ [b])).start then
      (marks (u ++ [b])).tag = next (marks u).tag ∧
      ∀ i, rootGap L v marks (u ++ [b]) (data v u i) ∧ rootGap L v marks (u ++ [b]) (data v (u ++ [b]) i)
    else
      (marks (u ++ [b])).tag = (marks u).tag ∧ storedTarget v (u ++ [b]) = storedTarget v u

private theorem sideChoices (b : Fin 3) (h : b ≠ center) : b = leftChild ∨ b = rightChild := by
  have hb := b.isLt
  have hn : b.val ≠ 0 := fun e => h (Fin.ext e)
  rcases (show b.val = 1 ∨ b.val = 2 by omega) with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

private theorem checks_iff_atNode (L : Layout k r) (v : Node → Fin (r + 1) → Node)
    (marks : Node → Mark k) (u : Node) :
    checks L treeLt (combine3 (v u) (v (u ++ [false])) (v (u ++ [true])))
      (marks u) (marks (u ++ [false])) (marks (u ++ [true])) ↔ AtNode L v marks u := by
  let vs := combine3 (v u) (v (u ++ [false])) (v (u ++ [true]))
  have hSide (choose : Bool) :
      let b := if choose then rightChild else leftChild
      let m := marks (u ++ [choose])
      (if m.start then m.tag = next (marks u).tag ∧ ∀ i : Fin r, ∀ c : Fin 3,
          (c = b ∨ c = center) → GapFree treeLt (decide (m.tag.val < k)) (vs (target b))
            (vs (cell b (extremum L m.tag))) (vs (cell c i))
       else m.tag = (marks u).tag ∧ vs (target b) = vs (target center)) ↔
      (if m.start then m.tag = next (marks u).tag ∧ ∀ i,
          rootGap L v marks (u ++ [choose]) (data v u i) ∧
            rootGap L v marks (u ++ [choose]) (data v (u ++ [choose]) i)
       else m.tag = (marks u).tag ∧ storedTarget v (u ++ [choose]) = storedTarget v u) := by
    dsimp only
    cases hb : (marks (u ++ [choose])).start
    · cases choose <;> simp only [Bool.false_eq_true, ite_false, ite_true, vs, target,
        combine3_block0, combine3_block1, combine3_block2, storedTarget]
    · simp only [ite_true]
      constructor
      · rintro ⟨ht, hg⟩
        refine ⟨ht, fun i => ⟨?_, ?_⟩⟩
        · have hh := hg i center (Or.inr rfl)
          cases choose <;> simpa only [Bool.false_eq_true, ite_false, ite_true, vs, cell, target,
            combine3_block0, combine3_block1, combine3_block2, rootGap, taggedExtremum, storedTarget, data] using hh
        · have hh := hg i (if choose then rightChild else leftChild) (Or.inl rfl)
          cases choose <;> simpa only [Bool.false_eq_true, ite_false, ite_true, vs, cell, target,
            combine3_block1, combine3_block2, rootGap, taggedExtremum, storedTarget, data] using hh
      · rintro ⟨ht, hg⟩
        refine ⟨ht, fun i c hc => ?_⟩
        rcases hc with rfl | rfl
        · cases choose <;> simpa only [Bool.false_eq_true, ite_false, ite_true, vs, cell, target,
            combine3_block1, combine3_block2, rootGap, taggedExtremum, storedTarget, data] using (hg i).2
        · cases choose <;> simpa only [Bool.false_eq_true, ite_false, ite_true, vs, cell, target,
            combine3_block0, combine3_block1, combine3_block2, rootGap, taggedExtremum, storedTarget, data] using (hg i).1
  constructor
  · rintro ⟨hl, hh, hs, he, hd⟩
    refine ⟨?_, ?_, hs, ?_, ?_⟩
    · intro i
      simpa only [data, cell, combine3_block0, combine3_block1, combine3_block2] using hl i
    · intro i
      simpa only [data, cell, combine3_block0, combine3_block1, combine3_block2] using hh i
    · intro h
      simpa only [storedTarget, data, cell, target, combine3_block0] using he h
    · intro b
      cases b
      · exact (hSide false).mp (by simpa only [Bool.false_eq_true, ite_false, ite_true, vs] using hd leftChild (by decide))
      · exact (hSide true).mp (by simpa only [ite_eq_right (show rightChild ≠ leftChild by decide), ite_true, vs] using hd rightChild (by decide))
  · intro h
    refine ⟨?_, ?_, h.oneStart, ?_, ?_⟩
    · intro i
      simpa only [data, cell, combine3_block0, combine3_block1, combine3_block2] using h.low i
    · intro i
      simpa only [data, cell, combine3_block0, combine3_block1, combine3_block2] using h.high i
    · intro he
      simpa only [storedTarget, data, cell, target, combine3_block0] using h.endpoint he
    · intro b hb
      rcases sideChoices b hb with rfl | rfl
      · simpa only [Bool.false_eq_true, ite_true, ite_false, vs] using (hSide false).mpr (h.edge false)
      · simpa only [ite_eq_right (show rightChild ≠ leftChild by decide), ite_true, vs] using (hSide true).mpr (h.edge true)

private theorem HasCertificate.atNode {L : Layout k r} {v : Node → Fin (r + 1) → Node}
    {marks : Node → Mark k} (h : HasCertificate L v marks) (u : Node) : AtNode L v marks u :=
  (checks_iff_atNode L v marks u).mp (h.2.1 u)

private theorem rootGap_auto (φ : OrderAuto) (lower : Bool) (t e c : Node) :
    GapFree treeLt lower (φ.toFun t) (φ.toFun e) (φ.toFun c) ↔ GapFree treeLt lower t e c := by
  simp only [GapFree, ← φ.map_lt]

private theorem extreme_auto (φ : OrderAuto) (lower : Bool) (x y z e : Node) :
    extreme treeLt lower (φ.toFun x) (φ.toFun y) (φ.toFun z) (φ.toFun e) ↔
      extreme treeLt lower x y z e := by
  have inj (a b : Node) : φ.toFun a = φ.toFun b ↔ a = b :=
    ⟨fun he => by simpa only [φ.left_inv] using congrArg φ.invFun he, congrArg φ.toFun⟩
  simp only [extreme, ← φ.map_lt, inj]

end LocalRescaling


section ApplyRescaling

open CutOrbits

private theorem subtree_refl (u : Node) : InSubtree u u := ⟨[], by simp⟩

private theorem subtree_trans {a b c : Node} (ha : InSubtree a b) (hb : InSubtree b c) :
    InSubtree a c := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨y ++ x, List.append_assoc ..⟩

private theorem subtree_child (u : Node) (b : Bool) : InSubtree (u ++ [b]) u := ⟨[b], rfl⟩

private theorem child_eq_root {u w : Node} {b : Bool} (hu : ¬ InSubtree u w)
    (h : InSubtree (u ++ [b]) w) : u ++ [b] = w := by
  obtain ⟨tail, ht⟩ := h
  have hl := congrArg List.length ht
  simp only [List.length_append, List.length_singleton] at hl
  by_cases hp : w.length ≤ u.length
  · exfalso
    apply hu
    have htake := congrArg (List.take w.length) ht
    rw [List.take_append_of_le_length hp, List.take_append_of_le_length (Nat.le_refl _),
      List.take_length] at htake
    obtain ⟨suffix, hs⟩ := List.take_prefix w.length u
    exact ⟨suffix, htake ▸ hs.symm⟩
  · have hnil := List.eq_nil_of_length_eq_zero (l := tail) (by omega)
    simpa [hnil] using ht

private noncomputable def shift (w : Node) (φ : OrderAuto) (v : Node → Fin r → Node) :
    Node → Fin r → Node :=
  by classical exact fun u i => if InSubtree u w then φ.toFun (v u i) else v u i

private theorem shift_inside (w : Node) (φ : OrderAuto) (v : Node → Fin r → Node)
    {u : Node} (h : InSubtree u w) (i : Fin r) : shift w φ v u i = φ.toFun (v u i) := by
  simp [shift, h]

private theorem shift_outside (w : Node) (φ : OrderAuto) (v : Node → Fin r → Node)
    {u : Node} (h : ¬ InSubtree u w) (i : Fin r) : shift w φ v u i = v u i := by
  simp [shift, h]

private theorem shift_certificate {L : Layout k r} {v : Node → Fin (r + 1) → Node}
    {marks : Node → Mark k} (h : HasCertificate L v marks)
    (w : Node) (φ : OrderAuto) (hs : (marks w).start = true)
    (fixHere : ∀ i, φ.toFun (data v w i) = data v w i)
    (fixParent : ∀ i, φ.toFun (data v (parent w) i) = data v (parent w) i) :
    HasCertificate L (shift w φ v) marks := by
  refine ⟨⟨h.1.1, h.1.2.1, fun i => ?_⟩, ?_, h.2.2⟩
  · by_cases hr : InSubtree [] w
    · simpa only [shift_inside w φ v hr, rootGap_auto] using h.1.2.2 i
    · simpa only [shift_outside w φ v hr] using h.1.2.2 i
  · intro u
    apply (checks_iff_atNode L _ marks u).mpr
    have hu := h.atNode u
    by_cases hi : InSubtree u w
    · have hChild (b : Bool) : InSubtree (u ++ [b]) w :=
        subtree_trans (subtree_child u b) hi
      refine ⟨fun i => ?_, fun i => ?_, hu.oneStart, fun he => ?_, fun b => ?_⟩
      · simpa only [data, shift_inside w φ v hi, shift_inside w φ v (hChild false),
          shift_inside w φ v (hChild true), extreme_auto] using hu.low i
      · simpa only [data, shift_inside w φ v hi, shift_inside w φ v (hChild false),
          shift_inside w φ v (hChild true), extreme_auto] using hu.high i
      · simpa only [storedTarget, data, shift_inside w φ v hi] using congrArg φ.toFun (hu.endpoint he)
      · have he := hu.edge b
        cases hm : (marks (u ++ [b])).start
        · simp only [hm, Bool.false_eq_true, ite_false] at he
          simp only [Bool.false_eq_true, ite_false]
          refine ⟨he.1, ?_⟩
          simpa only [storedTarget, shift_inside w φ v hi, shift_inside w φ v (hChild b)] using
            congrArg φ.toFun he.2
        · simp only [hm, ite_true] at he
          simp only [ite_true]
          refine ⟨he.1, fun i => ?_⟩
          simpa only [rootGap, taggedExtremum, storedTarget, data, shift_inside w φ v hi,
            shift_inside w φ v (hChild b), rootGap_auto] using he.2 i
    · have huData : ∀ i, data (shift w φ v) u i = data v u i :=
        fun i => shift_outside w φ v hi (i.castAdd 1)
      have hChildData (b : Bool) (i : Fin r) :
          data (shift w φ v) (u ++ [b]) i = data v (u ++ [b]) i := by
        by_cases hb : InSubtree (u ++ [b]) w
        · have he := child_eq_root hi hb
          rw [he]
          exact (shift_inside w φ v (subtree_refl w) (i.castAdd 1)).trans (fixHere i)
        · exact shift_outside w φ v hb _
      have hTarget : storedTarget (shift w φ v) u = storedTarget v u :=
        shift_outside w φ v hi (Fin.last r)
      refine ⟨fun i => ?_, fun i => ?_, hu.oneStart, fun he => ?_, fun b => ?_⟩
      · simpa only [huData, hChildData] using hu.low i
      · simpa only [huData, hChildData] using hu.high i
      · simpa only [hTarget, huData] using hu.endpoint he
      · have he := hu.edge b
        by_cases hb : InSubtree (u ++ [b]) w
        · have hw := child_eq_root hi hb
          have hp : parent w = u := by rw [← hw, parent_child]
          have hstart : (marks (u ++ [b])).start = true := by rwa [hw]
          simp only [hstart, ite_true] at he ⊢
          refine ⟨he.1, fun i => ?_⟩
          rw [huData, hChildData]
          have hf := fixParent i
          rw [hp] at hf
          have hg := he.2 i
          rw [hw] at hg ⊢
          have hext : φ.toFun (taggedExtremum L v marks w) = taggedExtremum L v marks w :=
            fixHere _
          have hExtShift : taggedExtremum L (shift w φ v) marks w = taggedExtremum L v marks w :=
            (shift_inside w φ v (subtree_refl w) _).trans hext
          have ht : storedTarget (shift w φ v) w = φ.toFun (storedTarget v w) :=
            shift_inside w φ v (subtree_refl w) _
          unfold rootGap at hg ⊢
          have h1 := (rootGap_auto φ _ _ _ _).mpr hg.1
          have h2 := (rootGap_auto φ _ _ _ _).mpr hg.2
          rw [hext, hf] at h1
          rw [hext, fixHere i] at h2
          rw [ht, hExtShift]
          exact ⟨h1, h2⟩
        · have ht : storedTarget (shift w φ v) (u ++ [b]) = storedTarget v (u ++ [b]) :=
            shift_outside w φ v hb _
          have hx : taggedExtremum L (shift w φ v) marks (u ++ [b]) =
              taggedExtremum L v marks (u ++ [b]) := hChildData b _
          simpa only [rootGap, ht, hx, hTarget, huData, hChildData] using he

end ApplyRescaling


section WindowTypes

open CutOrbits

private def window (v : Node → Fin r → Node) (u : Node) : Fin (3 * r) → Node :=
  combine3 (v u) (v (u ++ [false])) (v (u ++ [true]))

private def SameWindows (v w : Node → Fin r → Node) : Prop :=
  ∀ u, orderType r (v u) = orderType r (w u) ∧
    orderType (3 * r) (window v u) = orderType (3 * r) (window w u)

private theorem type_auto (φ : OrderAuto) (p : Fin r → Node) :
    orderType r (fun i => φ.toFun (p i)) = orderType r p :=
  orderType_eq_of_iff _ _ _ (fun i j => (φ.map_lt (p i) (p j)).symm)

private theorem combine3_map (φ : OrderAuto) (a b c : Fin r → Node) (i : Fin (3 * r)) :
    combine3 (fun j => φ.toFun (a j)) (fun j => φ.toFun (b j)) (fun j => φ.toFun (c j)) i =
      φ.toFun (combine3 a b c i) := by
  unfold combine3
  split
  · rfl
  · split <;> rfl

private theorem shift_windows {v : Node → Fin (r + 1) → Node}
    (w : Node) (φ : OrderAuto) (fixHere : ∀ i, φ.toFun (data v w i) = data v w i) :
    SameWindows (data (shift w φ v)) (data v) := by
  intro u
  by_cases h : InSubtree u w
  · have atInside (p : Node) (hp : InSubtree p w) :
        data (shift w φ v) p = fun i => φ.toFun (data v p i) :=
      funext (fun i => shift_inside w φ v hp _)
    have windowInside : window (data (shift w φ v)) u = fun i => φ.toFun (window (data v) u i) := by
      unfold window
      rw [atInside u h, atInside _ (subtree_trans (subtree_child u false) h),
        atInside _ (subtree_trans (subtree_child u true) h)]
      exact funext (combine3_map φ _ _ _)
    exact ⟨by rw [atInside u h, type_auto], by rw [windowInside, type_auto]⟩
  · have atOutside : data (shift w φ v) u = data v u := funext (fun i => shift_outside w φ v h _)
    have atChild (b : Bool) : data (shift w φ v) (u ++ [b]) = data v (u ++ [b]) := by
      funext i
      by_cases hb : InSubtree (u ++ [b]) w
      · rw [child_eq_root h hb]
        exact (shift_inside w φ v (subtree_refl w) _).trans (fixHere i)
      · exact shift_outside w φ v hb _
    exact ⟨by rw [atOutside], by simp only [window, atOutside, atChild]⟩

private theorem SameWindows.valid {A : GenTreeRegAuto s r d} {q : Node → Fin s}
    {v w : Node → Fin r → Node} (h : SameWindows w v) (hr : A.ValidRun q v) :
    A.ValidRun q w :=
  ⟨by simpa only [(h []).1] using hr.1,
   fun u => by
     have ht := (h u).2
     simp only [window] at ht
     simpa only [ht] using hr.2 u⟩

private theorem SameWindows.accepts {A : GenTreeRegAuto s r d} {q : Node → Fin s}
    {v w : Node → Fin r → Node} (h : SameWindows w v) (hr : A.GenBuchiAccepts q v) :
    A.GenBuchiAccepts q w := by
  intro π i n
  obtain ⟨m, hm, ha⟩ := hr π i n
  exact ⟨m, hm, by simpa only [(h (branchPrefix π m)).1] using ha⟩

end WindowTypes


section SuccessiveRescaling

open CutOrbits OrbitPairs

private theorem start_gaps {L : Layout k r} {v : Node → Fin (r + 1) → Node}
    {marks : Node → Mark k} (h : HasCertificate L v marks)
    (w : Node) (hs : (marks w).start = true) (i : Fin r) :
    rootGap L v marks w (data v w i) ∧ rootGap L v marks w (data v (parent w) i) := by
  cases he : w.reverse with
  | nil =>
    have hw : w = [] := by simpa using congrArg List.reverse he
    subst w
    exact ⟨h.1.2.2 i, h.1.2.2 i⟩
  | cons b rest =>
    have hw : w = rest.reverse ++ [b] := by
      simpa only [List.reverse_reverse, List.reverse_cons] using congrArg List.reverse he
    subst w
    have he := (h.atNode rest.reverse).edge b
    simp only [hs, ite_true] at he
    simpa only [parent_child] using (he.2 i).symm

private theorem target_bounded {L : Layout k r} {v : Node → Fin (r + 1) → Node}
    {marks : Node → Mark k} (h : HasCertificate L v marks) (w : Node) :
    storedTarget v w = taggedExtremum L v marks w ∨
      oriented (decide ((marks w).tag.val < k)) (storedTarget v w) (taggedExtremum L v marks w) := by
  obtain ⟨u, hu, htag, hval⟩ := h.exists_tagged_target w
  have hv : data v u (L.value (axis (marks w).tag)) = storedTarget v w := by
    rw [← htag]
    exact hval
  have hb := h.subtreeBounds (axis (marks w).tag) hu
  by_cases hl : (marks w).tag.val < k
  · have hnot : ¬ treeLt (storedTarget v w) (taggedExtremum L v marks w) := by
      simpa only [hv, taggedExtremum, extremum, ite_eq_left hl] using hb.1
    simpa only [decide_eq_true hl, oriented, ite_true] using
      (treeLt_total (storedTarget v w) (taggedExtremum L v marks w)).elim Or.inl
        (fun h => h.elim (fun ht => (hnot ht).elim) Or.inr)
  · have hnot : ¬ treeLt (taggedExtremum L v marks w) (storedTarget v w) := by
      simpa only [hv, taggedExtremum, extremum, ite_eq_right hl] using hb.2
    simpa only [decide_eq_false hl, oriented, Bool.false_eq_true, ite_false] using
      (treeLt_total (storedTarget v w) (taggedExtremum L v marks w)).elim Or.inl
        (fun h => h.elim Or.inr (fun ht => (hnot ht).elim))

private structure Improvement (L : Layout k r) (marks : Node → Mark k)
    (w : Node) (input output : Node → Fin (r + 1) → Node) : Prop where
  certificate : HasCertificate L output marks
  windows : SameWindows (data output) (data input)
  outside : ∀ u, ¬ InSubtree u w → output u = input u
  close : (marks w).start = true → ∀ c, treeCode c < treeCode w → rootGap L output marks w c

private theorem exists_improvement {L : Layout k r} {v : Node → Fin (r + 1) → Node}
    {marks : Node → Mark k} (h : HasCertificate L v marks) (w : Node) :
    ∃ out, Improvement L marks w v out := by
  by_cases hs : (marks w).start = true
  · let here := (List.finRange r).map (data v w)
    let above := (List.finRange r).map (data v (parent w))
    let samples := (List.range (treeCode w)).map treeDecode
    have hg : ∀ c ∈ here ++ above, rootGap L v marks w c := by
      intro c hc
      rcases List.mem_append.mp hc with hh | ha
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hh
        exact (start_gaps h w hs i).1
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
        exact (start_gaps h w hs i).2
    obtain ⟨φ, hExt, hFix, hClose⟩ := exists_squeeze (decide ((marks w).tag.val < k))
      (storedTarget v w) (taggedExtremum L v marks w) (here ++ above) samples (target_bounded h w) hg
    have hHere (i : Fin r) : φ.toFun (data v w i) = data v w i :=
      hFix _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
    have hPar (i : Fin r) : φ.toFun (data v (parent w) i) = data v (parent w) i :=
      hFix _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
    refine ⟨shift w φ v, shift_certificate h w φ hs hHere hPar, shift_windows w φ hHere,
      fun u hu => funext (fun i => shift_outside w φ v hu i), fun _ c hc => ?_⟩
    have hm : c ∈ samples :=
      List.mem_map.mpr ⟨treeCode c, List.mem_range.mpr hc, treeDecode_treeCode c⟩
    have he : φ.toFun (v w ((extremum L (marks w).tag).castAdd 1)) =
        v w ((extremum L (marks w).tag).castAdd 1) := hExt
    simpa only [rootGap, taggedExtremum, storedTarget, data,
      shift_inside w φ v (subtree_refl w), he] using hClose c hm
  · exact ⟨v, h, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun hh => (hs hh).elim⟩

private theorem treeCode_subtree {u w : Node} (h : InSubtree u w) : treeCode w ≤ treeCode u := by
  obtain ⟨tail, rfl⟩ := h
  induction w with
  | nil => exact Nat.zero_le _
  | cons b w ih =>
    cases b <;> simp only [List.cons_append, treeCode] <;> omega

private theorem length_le_code (u : Node) : u.length ≤ treeCode u := by
  induction u with
  | nil => decide
  | cons b u ih =>
    cases b <;> simp only [treeCode, List.length_cons] <;> omega

private noncomputable def stage {L : Layout k r} {v : Node → Fin (r + 1) → Node}
    {marks : Node → Mark k} (h : HasCertificate L v marks) :
    Nat → { out : Node → Fin (r + 1) → Node // HasCertificate L out marks }
  | 0 => ⟨v, h⟩
  | n + 1 =>
    let prev := stage h n
    ⟨Classical.choose (exists_improvement prev.2 (treeDecode n)),
      (Classical.choose_spec (exists_improvement prev.2 (treeDecode n))).certificate⟩

private theorem stage_improves {L : Layout k r} {v : Node → Fin (r + 1) → Node}
    {marks : Node → Mark k} (h : HasCertificate L v marks) (n : Nat) :
    Improvement L marks (treeDecode n) (stage h n).1 (stage h (n + 1)).1 :=
  Classical.choose_spec (exists_improvement (stage h n).2 (treeDecode n))

private noncomputable def settled {L : Layout k r} {v : Node → Fin (r + 1) → Node}
    {marks : Node → Mark k} (h : HasCertificate L v marks) (u : Node) : Fin (r + 1) → Node :=
  (stage h (treeCode u + 1)).1 u

private theorem stage_agrees {L : Layout k r} {v : Node → Fin (r + 1) → Node}
    {marks : Node → Mark k} (h : HasCertificate L v marks) (u : Node) (n : Nat)
    (hn : treeCode u < n) : (stage h n).1 u = settled h u := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : n = treeCode u
    · subst n
      rfl
    · have hno : ¬ InSubtree u (treeDecode n) := by
        intro hsub
        have hle := treeCode_subtree hsub
        rw [treeCode_treeDecode] at hle
        omega
      exact ((stage_improves h n).outside u hno).trans (ih (by omega))

private theorem stage_windows {L : Layout k r} {v : Node → Fin (r + 1) → Node}
    {marks : Node → Mark k} (h : HasCertificate L v marks) (n : Nat) :
    SameWindows (data (stage h n).1) (data v) := by
  induction n with
  | zero => exact fun _ => ⟨rfl, rfl⟩
  | succ n ih =>
    intro u
    have hw := (stage_improves h n).windows u
    exact ⟨hw.1.trans (ih u).1, hw.2.trans (ih u).2⟩

private theorem settled_certificate {L : Layout k r} {v : Node → Fin (r + 1) → Node}
    {marks : Node → Mark k} (h : HasCertificate L v marks) :
    HasCertificate L (settled h) marks := by
  refine ⟨(stage h 1).2.1, fun u => ?_, h.2.2⟩
  let n := treeCode u + treeCode (u ++ [false]) + treeCode (u ++ [true]) + 1
  have h0 := stage_agrees h u n (by dsimp [n]; omega)
  have h1 := stage_agrees h (u ++ [false]) n (by dsimp [n]; omega)
  have h2 := stage_agrees h (u ++ [true]) n (by dsimp [n]; omega)
  simpa only [h0, h1, h2] using (stage h n).2.2.1 u

private theorem settled_windows {L : Layout k r} {v : Node → Fin (r + 1) → Node}
    {marks : Node → Mark k} (h : HasCertificate L v marks) : SameWindows (data (settled h)) (data v) := by
  intro u
  let n := treeCode u + treeCode (u ++ [false]) + treeCode (u ++ [true]) + 1
  have h0 := stage_agrees h u n (by dsimp [n]; omega)
  have h1 := stage_agrees h (u ++ [false]) n (by dsimp [n]; omega)
  have h2 := stage_agrees h (u ++ [true]) n (by dsimp [n]; omega)
  change orderType r (data (settled h) u) = _ ∧ orderType (3 * r) (window (data (settled h)) u) = _
  have dh (p : Node) (hp : (stage h n).1 p = settled h p) :
      data (stage h n).1 p = data (settled h) p := by
    funext i
    simp only [data, hp]
  simpa only [window, dh u h0, dh _ h1, dh _ h2] using stage_windows h n u

private theorem settled_close {L : Layout k r} {v : Node → Fin (r + 1) → Node}
    {marks : Node → Mark k} (h : HasCertificate L v marks) (u : Node)
    (hs : (marks u).start = true) (c : Node) (hc : treeCode c < treeCode u) :
    rootGap L (settled h) marks u c := by
  have step := (stage_improves h (treeCode u)).close
  rw [treeDecode_treeCode] at step
  exact step hs c hc

end SuccessiveRescaling


section CofinalPaths

private theorem AtNode.tagStep {L : Layout k r} {v : Node → Fin (r + 1) → Node}
    {marks : Node → Mark k} {u : Node} (h : AtNode L v marks u) (b : Bool) :
    (marks (u ++ [b])).tag =
      if (marks (u ++ [b])).start then next (marks u).tag else (marks u).tag := by
  have he := h.edge b
  cases hs : (marks (u ++ [b])).start <;> simp only [hs, Bool.false_eq_true, ite_false, ite_true] at he ⊢
  all_goals exact he.1

private theorem exists_first_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  classical
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hsm : ∃ m, m < n ∧ P m
    · obtain ⟨m, hm, hp⟩ := hsm
      exact ih m hm hp
    · exact ⟨n, hn, fun m hm mp => hsm ⟨m, hm, mp⟩⟩

private theorem next_start {L : Layout k r} {v : Node → Fin (r + 1) → Node}
    {marks : Node → Mark k} (h : HasCertificate L v marks) (π : Nat → Bool) (n : Nat) :
    ∃ m, n < m ∧ (marks (branchPrefix π m)).start = true ∧
      (marks (branchPrefix π m)).tag = next (marks (branchPrefix π n)).tag := by
  let M (i : Nat) := marks (branchPrefix π i)
  obtain ⟨m, ⟨hm, hs⟩, hFirst⟩ := exists_first_nat
    (fun j => n < j ∧ (M j).start = true) (h.2.2 π (n + 1))
  have step (j : Nat) : (M (j + 1)).tag =
        if (M (j + 1)).start then next (M j).tag else (M j).tag :=
    (h.atNode (branchPrefix π j)).tagStep (π j)
  have old (j : Nat) (hj : n ≤ j) (hj' : j < m) : (M j).tag = (M n).tag := by
    induction j with
    | zero =>
      have he : n = 0 := by omega
      rw [he]
    | succ j ih =>
      by_cases he : n = j + 1
      · rw [he]
      · have hno : (M (j + 1)).start = false := by
          cases hf : (M (j + 1)).start
          · rfl
          · exact (hFirst (j + 1) hj' ⟨by omega, hf⟩).elim
        rw [step, hno]
        exact ih (by omega) (by omega)
  refine ⟨m, hm, hs, ?_⟩
  cases m with
  | zero => omega
  | succ m =>
    change (M (m + 1)).tag = next (M n).tag
    rw [step, hs]
    simp only [ite_true]
    rw [old m (by omega) (by omega)]

private theorem cofinal_tags {L : Layout k r} {v : Node → Fin (r + 1) → Node}
    {marks : Node → Mark k} (h : HasCertificate L v marks) (π : Nat → Bool)
    (tag : Fin (2 * k)) (n : Nat) :
    ∃ m, n ≤ m ∧ (marks (branchPrefix π m)).start = true ∧
      (marks (branchPrefix π m)).tag = tag := by
  let M (i : Nat) := marks (branchPrefix π i)
  obtain ⟨j, hj, hs⟩ := h.2.2 π n
  have reach (a : Nat) : ∃ i, j ≤ i ∧ (M i).start = true ∧
      (M i).tag.val = ((M j).tag.val + a) % (2 * k) := by
    induction a with
    | zero =>
      exact ⟨j, Nat.le_refl _, hs, by simp only [Nat.add_zero, Nat.mod_eq_of_lt (M j).tag.isLt]⟩
    | succ a ih =>
      obtain ⟨i, hji, hi, hv⟩ := ih
      obtain ⟨m, hm, hms, hmt⟩ := next_start h π i
      refine ⟨m, Nat.le_trans hji (Nat.le_of_lt hm), hms, ?_⟩
      change (marks (branchPrefix π m)).tag.val = _
      rw [hmt]
      change ((M i).tag.val + 1) % (2 * k) = _
      rw [hv, Nat.mod_add_mod, Nat.add_assoc]
  obtain ⟨i, hji, hi, hv⟩ := reach (tag.val + 2 * k - (M j).tag.val)
  have he : (M j).tag.val + (tag.val + 2 * k - (M j).tag.val) = tag.val + 2 * k := by
    have := (M j).tag.isLt
    omega
  rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt tag.isLt] at hv
  exact ⟨i, Nat.le_trans hj hji, hi, Fin.ext hv⟩

private def follow (step : Node → Bool) (u : Node) : Nat → Node
  | 0 => u
  | n + 1 => let w := follow step u n; w ++ [step w]

private theorem follow_subtree (step : Node → Bool) (u : Node) (n : Nat) :
    InSubtree (follow step u n) u := by
  induction n with
  | zero => exact subtree_refl _
  | succ n ih => exact subtree_trans (subtree_child _ _) ih

private theorem follow_branch (step : Node → Bool) (u : Node) :
    ∃ π : Nat → Bool, ∀ n, branchPrefix π (u.length + n) = follow step u n := by
  let π (i : Nat) : Bool := if hi : i < u.length then u[i] else step (follow step u (i - u.length))
  have hprefix (n : Nat) (hn : n ≤ u.length) : branchPrefix π n = u.take n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [branchPrefix, ih (by omega), List.take_succ_eq_append_getElem (by omega)]
      simp [π, show n < u.length by omega]
  refine ⟨π, fun n => ?_⟩
  induction n with
  | zero => simpa only [Nat.add_zero, List.take_length, follow] using hprefix _ (Nat.le_refl _)
  | succ n ih =>
    rw [← Nat.add_assoc, branchPrefix, ih]
    simp [π, follow, show ¬ u.length + n < u.length by omega]

end CofinalPaths


section ExactRealization

open OrbitPairs

private theorem claim_recurrence {L : Layout k r} {v : Node → Fin (r + 1) → Node}
    {marks : Node → Mark k} (h : HasCertificate L v marks) (tag : Fin (2 * k)) (u : Node) :
    let value := fun w => data v w (L.value (axis tag))
    let claim := fun w => data v w (extremum L tag)
    claim u = value u ∨ claim u = claim (u ++ [false]) ∨ claim u = claim (u ++ [true]) := by
  by_cases ht : tag.val < k
  · simpa only [extremum, ite_eq_left ht] using ((h.atNode u).low (axis tag)).1
  · simpa only [extremum, ite_eq_right ht] using ((h.atNode u).high (axis tag)).1

private theorem cofinal_values {L : Layout k r} {v : Node → Fin (r + 1) → Node}
    {marks : Node → Mark k} (h : HasCertificate L v marks)
    (close : ∀ u, (marks u).start = true → ∀ c, treeCode c < treeCode u → rootGap L v marks u c)
    (tag : Fin (2 * k)) (u c : Node)
    (hc : oriented (decide (tag.val < k)) c (data v u (extremum L tag))) :
    ∃ w, InSubtree w u ∧ oriented (decide (tag.val < k)) c (data v w (L.value (axis tag))) := by
  apply Classical.byContradiction
  intro hno
  let claim (w : Node) := data v w (extremum L tag)
  let step (w : Node) : Bool := if claim (w ++ [false]) = claim u then false else true
  have move (w : Node) (hw : InSubtree w u) (he : claim w = claim u) :
      claim (w ++ [step w]) = claim u := by
    have hne : claim w ≠ data v w (L.value (axis tag)) :=
      fun e => hno ⟨w, hw, (he.symm.trans e) ▸ hc⟩
    rcases (claim_recurrence h tag w).resolve_left hne with hl | hr
    · have hl' := hl.symm.trans he
      rw [show step w = false from ite_eq_left hl']
      exact hl'
    · by_cases h₀ : claim (w ++ [false]) = claim u
      · rw [show step w = false from ite_eq_left h₀]
        exact h₀
      · rw [show step w = true from ite_eq_right h₀]
        exact hr.symm.trans he
  have follow_claim (n : Nat) : claim (follow step u n) = claim u := by
    induction n with
    | zero => rfl
    | succ n ih => exact move _ (follow_subtree _ _ _) ih
  obtain ⟨π, hπ⟩ := follow_branch step u
  obtain ⟨m, hm, hs, htag⟩ := cofinal_tags h π tag (u.length + treeCode c + 1)
  let start := branchPrefix π m
  have hdepth : start.length = m := branchPrefix_length π m
  have hcodes := length_le_code start
  have hcode : treeCode c < treeCode start := by omega
  let j := m - u.length
  have hj : u.length + j = m := by dsimp [j]; omega
  have hv : start = follow step u j := by simpa only [hj] using hπ j
  have hsub : InSubtree start u := hv ▸ follow_subtree step u j
  have hclaim : claim start = claim u := hv ▸ follow_claim j
  have hg := close start hs c hcode
  have ht : (marks start).tag = tag := htag
  have hg' : GapFree treeLt (decide (tag.val < k)) (storedTarget v start) (claim u) c := by
    rw [← hclaim]
    simpa only [rootGap, taggedExtremum, ht, claim] using hg
  have ht' := (gapFree_iff ..).mp hg' hc
  obtain ⟨w, hw, hwtag, hval⟩ := h.exists_tagged_target start
  have hwtag' : (marks w).tag = tag := hwtag.trans htag
  rw [hwtag'] at hval
  apply hno
  refine ⟨w, subtree_trans hw hsub, ?_⟩
  change oriented (decide (tag.val < k)) c (v w ((L.value (axis tag)).castAdd 1))
  rw [hval]
  exact ht'

private theorem le_of_not_lt (O : AxisOrder Node) {x y : Node} (h : ¬ O.lt y x) : O.le x y :=
  (O.total x y).elim Or.inl (fun hp => hp.elim Or.inr (fun ha => (h ha).elim))

private theorem exact_of_close {L : Layout k r} {v : Node → Fin (r + 1) → Node}
    {marks : Node → Mark k} (h : HasCertificate L v marks)
    (close : ∀ u, (marks u).start = true → ∀ c, treeCode c < treeCode u → rootGap L v marks u c) :
    Exact L (data v) := by
  intro i u
  refine ⟨⟨fun w hw => le_of_not_lt treeAxisOrder (h.subtreeBounds i hw).2, ?_⟩,
    ⟨fun w hw => le_of_not_lt (reverseOrder treeAxisOrder) (h.subtreeBounds i hw).1, ?_⟩⟩
  · intro c hc
    apply le_of_not_lt
    intro hlt
    let tag : Fin (2 * k) := ⟨k + i.val, by have := i.isLt; omega⟩
    have ha : axis tag = i := by
      apply Fin.ext
      change (k + i.val) % k = i.val
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
    have hd : ¬ tag.val < k := by dsimp [tag]; omega
    have he : extremum L tag = L.upper i := by simp [extremum, hd, ha]
    have hg : oriented (decide (tag.val < k)) c (data v u (extremum L tag)) := by
      simpa only [he, decide_eq_false hd, oriented, Bool.false_eq_true, ite_false, treeAxisOrder] using hlt
    obtain ⟨w, hw, hp⟩ := cofinal_values h close tag u c hg
    have hp' : treeLt c (data v w (L.value i)) := by
      simpa only [ha, decide_eq_false hd, oriented, Bool.false_eq_true, ite_false] using hp
    exact treeLt_irrefl c (treeAxisOrder.lt_of_lt_le hp' (hc w hw))
  · intro c hc
    apply le_of_not_lt
    intro hlt
    let tag : Fin (2 * k) := ⟨i.val, by have := i.isLt; omega⟩
    have ha : axis tag = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have hd : tag.val < k := i.isLt
    have he : extremum L tag = L.lower i := by simp [extremum, hd, ha]
    have hg : oriented (decide (tag.val < k)) c (data v u (extremum L tag)) := by
      simpa only [he, decide_eq_true hd, oriented, ite_true, reverseOrder, treeAxisOrder] using hlt
    obtain ⟨w, hw, hp⟩ := cofinal_values h close tag u c hg
    have hp' : treeLt (data v w (L.value i)) c := by
      simpa only [ha, decide_eq_true hd, oriented, ite_true] using hp
    exact treeLt_irrefl c ((reverseOrder treeAxisOrder).lt_of_lt_le hp' (hc w hw))

/-- A certificate can be realized with exact full-subtree extrema, preserving the
order types of each node and of each parent/children register tuple. -/
theorem realize_certificate {L : Layout k r} (A : GenTreeRegAuto s r d)
    {q : Node → Fin s} {v : Node → Fin (r + 1) → Node} {marks : Node → Mark k}
    (hv : A.ValidRun q (data v)) (ha : A.GenBuchiAccepts q (data v))
    (h : HasCertificate L v marks) :
    ∃ w : Node → Fin r → Node, A.ValidRun q w ∧ A.GenBuchiAccepts q w ∧ Exact L w := by
  have hw := settled_windows h
  exact ⟨data (settled h), hw.valid hv, hw.accepts ha,
    exact_of_close (settled_certificate h) (settled_close h)⟩

/-- Executable emptiness test for exact full-subtree extrema, including the
degenerate case with no extrema constraints. -/
def isExactNonempty (L : Layout k r) (A : GenTreeRegAuto s r d) : Bool :=
  if k = 0 then genTreeRegIsNonempty A else isNonempty L (lift A)

theorem isExactNonempty_iff (L : Layout k r) (A : GenTreeRegAuto s r d) :
    isExactNonempty L A = true ↔
      ∃ (q : Node → Fin s) (v : Node → Fin r → Node),
        A.ValidRun q v ∧ A.GenBuchiAccepts q v ∧ Exact L v := by
  by_cases hk : k = 0
  · subst k
    simp only [isExactNonempty, ite_true, genTreeRegIsNonempty_iff]
    constructor
    · rintro ⟨q, v, hv, ha⟩
      exact ⟨q, v, hv, ha, fun i => Fin.elim0 i⟩
    · rintro ⟨q, v, hv, ha, _⟩
      exact ⟨q, v, hv, ha⟩
  · simp only [isExactNonempty, ite_eq_right hk]
    constructor
    · intro h
      obtain ⟨q, v, m, hv, ha, hc⟩ := (isNonempty_lift_iff L A).mp h
      obtain ⟨w, hw, hwa, he⟩ := realize_certificate A hv ha hc
      exact ⟨q, w, hw, hwa, he⟩
    · rintro ⟨q, v, hv, ha, he⟩
      exact accepts_of_exact L A (Nat.pos_of_ne_zero hk) hv ha he

end ExactRealization

end FO2PO.TreeExtrema

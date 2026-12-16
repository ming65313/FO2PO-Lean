import FO2PO.TreeRegisters

/-! Local summaries for filtered comparisons at a node and its inorder neighbors. -/

namespace FO2PO.TreeQueries

open TreeRegisters OrbitPairs ModelPrep

abbrev Node := List Bool

structure Summary (X : Type) where
  bound : X
  attained : Bool

variable {X : Type} (O : AxisOrder X) (bot : X) (val : Node → X)

/-- The summary of real candidates records the exact bound of the candidates
with a fallback value, and whether a candidate realizes that bound. -/
structure Summarizes (P : Node → Prop) (s : Summary X) : Prop where
  sup : IsSupWithBot O bot val P s.bound
  hit : s.attained = true ↔ ∃ u, P u ∧ val u = s.bound

/-- A parent can compute the summary of a union using only the summaries of
its two parts. This relation uses only local order tests and finite flags. -/
structure Merge (a b m : Summary X) : Prop where
  leftBound : O.le a.bound m.bound
  rightBound : O.le b.bound m.bound
  selected : m.bound = a.bound ∨ m.bound = b.bound
  attained : m.attained = true ↔
    (a.attained = true ∧ a.bound = m.bound) ∨ (b.attained = true ∧ b.bound = m.bound)

private theorem le_trans {a b c : X} (hab : O.le a b) (hbc : O.le b c) : O.le a c := by
  rcases hab with rfl | h
  · exact hbc
  · exact Or.inr (O.lt_of_lt_le h hbc)

private theorem not_lt (a b : X) (h : ¬ O.lt b a) : O.le a b :=
  (O.total a b).elim Or.inl (fun p => p.elim Or.inr (fun hp => (h hp).elim))

/-- Executable interpretation of a union summary in a finite order-type code. -/
def mergeRank (a b m : Summary Nat) : Bool :=
  (decide (a.bound ≤ m.bound) && decide (b.bound ≤ m.bound)) &&
    (m.bound == a.bound || m.bound == b.bound) &&
    (m.attained == ((a.attained && a.bound == m.bound) || (b.attained && b.bound == m.bound)))

def Summary.map (f : X → Y) (s : Summary X) : Summary Y :=
  ⟨f s.bound, s.attained⟩

theorem mergeRank_iff {n : Nat} (values : Fin n → X) (rank : Fin n → Nat)
    (horder : ∀ i j, rank i ≤ rank j ↔ O.le (values i) (values j))
    (a b m : Summary (Fin n)) :
    mergeRank (a.map rank) (b.map rank) (m.map rank) = true ↔
      Merge O (a.map values) (b.map values) (m.map values) := by
  have eqRank (i j : Fin n) : rank i = rank j ↔ values i = values j := by
    constructor
    · intro h
      exact O.le_antisymm ((horder ..).mp (Nat.le_of_eq h)) ((horder ..).mp (Nat.le_of_eq h.symm))
    · intro h
      exact Nat.le_antisymm ((horder ..).mpr (Or.inl h)) ((horder ..).mpr (Or.inl h.symm))
  simp only [mergeRank, Summary.map, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, eqRank]
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, hs⟩, hm⟩
    refine ⟨(horder ..).mp (of_decide_eq_true ha), (horder ..).mp (of_decide_eq_true hb), hs, ?_⟩
    simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, eqRank] using
      Bool.eq_iff_iff.mp hm
  · intro h
    refine ⟨⟨⟨decide_eq_true ((horder ..).mpr h.leftBound),
      decide_eq_true ((horder ..).mpr h.rightBound)⟩, h.selected⟩, Bool.eq_iff_iff.mpr ?_⟩
    simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, eqRank] using h.attained

/-- Apply the finite merge test to the coordinate ranks extracted from an
actual register tuple. -/
theorem mergeOrderType_iff {n : Nat} (values : Fin n → Node) (a b m : Summary (Fin n)) :
    let rank := fun i => (rankOfCode n (orderType n values) i).val
    mergeRank (a.map rank) (b.map rank) (m.map rank) = true ↔
      Merge treeAxisOrder (a.map values) (b.map values) (m.map values) := by
  dsimp only
  apply mergeRank_iff
  intro i j
  let p := rankOfCode n (orderType n values) i
  let q := rankOfCode n (orderType n values) j
  change p.val ≤ q.val ↔ values i = values j ∨ treeLt (values i) (values j)
  rw [show p.val ≤ q.val ↔ p.val = q.val ∨ p.val < q.val by omega]
  rw [← Fin.ext_iff, rankOfCode_orderType_eq_iff, rankOfCode_orderType_lt_iff]

theorem Summarizes.congr {P Q : Node → Prop} {s : Summary X}
    (h : Summarizes O bot val P s) (hPQ : ∀ u, P u ↔ Q u) : Summarizes O bot val Q s := by
  simpa only [show Q = P from funext (fun u => propext (hPQ u).symm)] using h

theorem Merge.summarizes {P Q : Node → Prop} {a b m : Summary X}
    (h : Merge O a b m) (ha : Summarizes O bot val P a) (hb : Summarizes O bot val Q b) :
    Summarizes O bot val (fun u => P u ∨ Q u) m := by
  refine ⟨⟨le_trans O ha.sup.1 h.leftBound, ?_, ?_⟩, ?_⟩
  · intro u hu
    exact hu.elim (fun hp => le_trans O (ha.sup.2.1 u hp) h.leftBound)
      (fun hq => le_trans O (hb.sup.2.1 u hq) h.rightBound)
  · intro z hz hu
    rcases h.selected with he | he
    · rw [he]
      exact ha.sup.2.2 z hz (fun u h => hu u (Or.inl h))
    · rw [he]
      exact hb.sup.2.2 z hz (fun u h => hu u (Or.inr h))
  · rw [h.attained]
    constructor
    · rintro (⟨ht, he⟩ | ⟨ht, he⟩)
      · obtain ⟨u, hp, hv⟩ := ha.hit.mp ht
        exact ⟨u, Or.inl hp, hv.trans he⟩
      · obtain ⟨u, hq, hv⟩ := hb.hit.mp ht
        exact ⟨u, Or.inr hq, hv.trans he⟩
    · rintro ⟨u, hu, he⟩
      rcases hu with hp | hq
      · have hm : a.bound = m.bound :=
          O.le_antisymm h.leftBound (he ▸ ha.sup.2.1 u hp)
        exact Or.inl ⟨ha.hit.mpr ⟨u, hp, he.trans hm.symm⟩, hm⟩
      · have hm : b.bound = m.bound :=
          O.le_antisymm h.rightBound (he ▸ hb.sup.2.1 u hq)
        exact Or.inr ⟨hb.hit.mpr ⟨u, hq, he.trans hm.symm⟩, hm⟩

/-- Merge two summaries by taking the greater bound and combining the hit
flags when the two bounds coincide. -/
noncomputable def mergeSummary (a b : Summary X) : Summary X := by
  classical
  let bound := O.high a.bound b.bound
  exact ⟨bound, (a.attained && (decide (a.bound = bound))) ||
    (b.attained && (decide (b.bound = bound)))⟩

theorem mergeSummary_spec (a b : Summary X) : Merge O a b (mergeSummary O a b) := by
  refine ⟨O.left_le_high _ _, O.right_le_high _ _, ?_, ?_⟩
  · rcases O.le_total a.bound b.bound with h | h
    · exact Or.inr (O.high_right h)
    · exact Or.inl (O.high_left h)
  · simp [mergeSummary, Bool.or_eq_true, Bool.and_eq_true]

/-- The fallback must be no greater than the threshold. A strict success
always has an actual candidate, even if the supremum is not attained. -/
theorem Summarizes.strictQuery {P : Node → Prop} {s : Summary X}
    (h : Summarizes O bot val P s) (t : X) (ht : O.le bot t) :
    O.lt t s.bound ↔ ∃ u, P u ∧ O.lt t (val u) := by
  classical
  constructor
  · intro hl
    apply Classical.byContradiction
    intro hn
    have hub : ∀ u, P u → O.le (val u) t :=
      fun u hp => not_lt O _ _ (fun hu => hn ⟨u, hp, hu⟩)
    exact O.irrefl _ (O.lt_of_lt_le hl (h.sup.2.2 t ht hub))
  · rintro ⟨u, hp, hl⟩
    exact O.lt_of_lt_le hl (h.sup.2.1 u hp)

/-- A weak query succeeds at equality precisely when a real candidate
attains the recorded bound. -/
theorem Summarizes.weakQuery {P : Node → Prop} {s : Summary X}
    (h : Summarizes O bot val P s) (t : X) (ht : O.le bot t) :
    (O.lt t s.bound ∨ (t = s.bound ∧ s.attained = true)) ↔ ∃ u, P u ∧ O.le t (val u) := by
  constructor
  · rintro (hl | ⟨he, hh⟩)
    · obtain ⟨u, hp, hlt⟩ := (h.strictQuery O bot val t ht).mp hl
      exact ⟨u, hp, Or.inr hlt⟩
    · obtain ⟨u, hp, hv⟩ := h.hit.mp hh
      exact ⟨u, hp, Or.inl (he.trans hv.symm)⟩
  · rintro ⟨u, hp, hle⟩
    have hub := h.sup.2.1 u hp
    rcases le_trans O hle hub with he | hl
    · exact Or.inr ⟨he, h.hit.mpr ⟨u, hp, O.le_antisymm hub (he ▸ hle)⟩⟩
    · exact Or.inl hl

/-- Check a strict or weak comparison to some real candidate using its
summary and the ranks of the current register window. -/
def thresholdRank (weak : Bool) (t : Nat) (s : Summary Nat) : Bool :=
  decide (t < s.bound) || (weak && (t == s.bound) && s.attained)

theorem thresholdOrderType_iff {n : Nat} (values : Fin n → Node) (weak : Bool)
    (t : Fin n) (s : Summary (Fin n)) (bot : Node) (val : Node → Node) (P : Node → Prop)
    (hs : Summarizes treeAxisOrder bot val P (s.map values))
    (hb : treeAxisOrder.le bot (values t)) :
    let rank := fun i => (rankOfCode n (orderType n values) i).val
    thresholdRank weak (rank t) (s.map rank) = true ↔
      ∃ u, P u ∧ (if weak then treeAxisOrder.le (values t) (val u) else treeLt (values t) (val u)) := by
  have ht : (rankOfCode n (orderType n values) t).val <
      (rankOfCode n (orderType n values) s.bound).val ↔ treeLt (values t) (values s.bound) :=
    rankOfCode_orderType_lt_iff n values t s.bound
  have he : (rankOfCode n (orderType n values) t).val =
      (rankOfCode n (orderType n values) s.bound).val ↔ values t = values s.bound := by
    rw [← Fin.ext_iff, rankOfCode_orderType_eq_iff]
  have hDec : decide ((rankOfCode n (orderType n values) t).val <
      (rankOfCode n (orderType n values) s.bound).val) = true ↔ treeLt (values t) (values s.bound) :=
    ⟨fun h => ht.mp (of_decide_eq_true h), fun h => decide_eq_true (ht.mpr h)⟩
  cases weak
  · have hEq := Summarizes.strictQuery treeAxisOrder bot val hs (values t) hb
    simp only [thresholdRank, Summary.map, Bool.false_and, Bool.or_false,
      Bool.false_eq_true, ite_false]
    exact hDec.trans hEq
  · have hEq := Summarizes.weakQuery treeAxisOrder bot val hs (values t) hb
    simp only [thresholdRank, Summary.map, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, ite_true, he]
    exact (or_congr hDec Iff.rfl).trans hEq

inductive Side where
  | before | after

def Side.near : Side → Bool
  | .before => false
  | .after => true

def Side.inside : Side → Node → Node → Prop
  | .before => treeLt
  | .after => fun u v => treeLt v u

def Side.outside : Side → Node → Node → Prop
  | .before => StrictlyBeforeOutside
  | .after => StrictlyAfterOutside

private theorem outside_root (s : Side) (u : Node) : ¬ s.outside u [] := by
  cases s
  · exact strictlyBeforeOutside_nil u
  · exact strictlyAfterOutside_nil u

private theorem outside_near (s : Side) (u v : Node) :
    s.outside u (v ++ [s.near]) ↔ s.outside u v := by
  cases s
  · exact strictlyBeforeOutside_append_false u v
  · exact strictlyAfterOutside_append_true u v

private theorem outside_far (s : Side) (u v : Node) :
    s.outside u (v ++ [!s.near]) ↔
      s.outside u v ∨ u = v ∨ InSubtree u (v ++ [s.near]) := by
  cases s
  · exact strictlyBeforeOutside_append_true u v
  · exact strictlyAfterOutside_append_false u v

private theorem inside_split (s : Side) (u v : Node) :
    s.inside u v ↔ s.outside u v ∨ InSubtree u (v ++ [s.near]) := by
  cases s
  · exact treeLt_iff_outside_or_left u v
  · exact treeLt_iff_outside_or_right u v

private theorem emptySummary (P : Node → Prop) (h : ∀ u, ¬ P u) :
    Summarizes O bot val P ⟨bot, false⟩ :=
  ⟨⟨Or.inl rfl, fun u hu => (h u hu).elim, fun _ hz _ => hz⟩,
    ⟨by simp, fun ⟨u, hu, _⟩ => (h u hu).elim⟩⟩

def point (mask : Node → Bool) (v : Node) : Summary X :=
  if mask v then ⟨val v, true⟩ else ⟨bot, false⟩

private theorem pointSummary (mask : Node → Bool) (v : Node) (h : O.le bot (val v)) :
    Summarizes O bot val (fun u => mask u = true ∧ u = v) (point bot val mask v) := by
  cases hm : mask v
  · simp only [point, hm, Bool.false_eq_true, ite_false]
    exact emptySummary O bot val _ (fun u ⟨hu, he⟩ => by subst u; rw [hm] at hu; contradiction)
  · simp only [point, hm, ite_true]
    refine ⟨⟨h, ?_, ?_⟩, ?_⟩
    · rintro u ⟨_, rfl⟩
      exact Or.inl rfl
    · exact fun z _ h => h v ⟨hm, rfl⟩
    · exact ⟨fun _ => ⟨v, ⟨hm, rfl⟩, rfl⟩, fun _ => rfl⟩

/-- Inorder queries use exact descendant summaries and two finite unions at
each step down the tree. The direction can select a strict prefix or suffix. -/
theorem inorderSummary (s : Side) (mask : Node → Bool) (below : ∀ v, O.le bot (val v))
    (sub out mid result : Node → Summary X)
    (hSub : ∀ v, Summarizes O bot val (fun u => mask u = true ∧ InSubtree u v) (sub v))
    (hRoot : out [] = ⟨bot, false⟩)
    (hNear : ∀ v, out (v ++ [s.near]) = out v)
    (hMid : ∀ v, Merge O (out v) (point bot val mask v) (mid v))
    (hFar : ∀ v, Merge O (mid v) (sub (v ++ [s.near])) (out (v ++ [!s.near])))
    (hResult : ∀ v, Merge O (out v) (sub (v ++ [s.near])) (result v)) :
    ∀ v, Summarizes O bot val (fun u => mask u = true ∧ s.inside u v) (result v) := by
  let P := fun v => Summarizes O bot val (fun u => mask u = true ∧ s.outside u v) (out v)
  have hnil : P [] := by
    unfold P
    rw [hRoot]
    exact emptySummary O bot val _ (fun u hu => outside_root s u hu.2)
  have hstep : ∀ v b, P v → P (v ++ [b]) := by
    intro v b hv
    by_cases h : b = s.near
    · rw [h]
      unfold P
      rw [hNear]
      exact Summarizes.congr O bot val hv (fun u => and_congr_right (fun _ => (outside_near s u v).symm))
    · have hb : b = !s.near := by cases b <;> cases s <;> simp_all [Side.near]
      rw [hb]
      have hm := Merge.summarizes O bot val (hMid v) hv (pointSummary O bot val mask v (below v))
      have ht := Merge.summarizes O bot val (hFar v) hm (hSub (v ++ [s.near]))
      apply Summarizes.congr O bot val ht
      intro u
      rw [outside_far]
      constructor
      · rintro ((⟨hm, hOut⟩ | ⟨hm, he⟩) | ⟨hm, hIn⟩)
        · exact ⟨hm, Or.inl hOut⟩
        · exact ⟨hm, Or.inr (Or.inl he)⟩
        · exact ⟨hm, Or.inr (Or.inr hIn)⟩
      · rintro ⟨hm, hOut | he | hIn⟩
        · exact Or.inl (Or.inl ⟨hm, hOut⟩)
        · exact Or.inl (Or.inr ⟨hm, he⟩)
        · exact Or.inr ⟨hm, hIn⟩
  have hAll (v : Node) : P v := by
    have hrev : ∀ (u : Node), P u.reverse := by
      intro u
      induction u with
      | nil => exact hnil
      | cons b u ih => simpa only [List.reverse_cons] using hstep u.reverse b ih
    simpa only [List.reverse_reverse] using hrev v.reverse
  intro v
  have h := Merge.summarizes O bot val (hResult v) (hAll v) (hSub (v ++ [s.near]))
  refine Summarizes.congr O bot val h (fun u => ?_)
  rw [inside_split]
  constructor
  · rintro (⟨hm, hOut⟩ | ⟨hm, hIn⟩)
    · exact ⟨hm, Or.inl hOut⟩
    · exact ⟨hm, Or.inr hIn⟩
  · rintro ⟨hm, hOut | hIn⟩
    · exact Or.inl ⟨hm, hOut⟩
    · exact Or.inr ⟨hm, hIn⟩

/-- Construct the prefix or suffix registers from the descendant summaries.
The equations supplied here are the local recurrence used by the compiler. -/
theorem exists_inorderSummary (s : Side) (mask : Node → Bool)
    (below : ∀ v, O.le bot (val v)) (sub : Node → Summary X)
    (hSub : ∀ v, Summarizes O bot val (fun u => mask u = true ∧ InSubtree u v) (sub v)) :
    ∃ out mid result : Node → Summary X,
      out [] = ⟨bot, false⟩ ∧
      (∀ v, out (v ++ [s.near]) = out v) ∧
      (∀ v, Merge O (out v) (point bot val mask v) (mid v)) ∧
      (∀ v, Merge O (mid v) (sub (v ++ [s.near])) (out (v ++ [!s.near]))) ∧
      (∀ v, Merge O (out v) (sub (v ++ [s.near])) (result v)) ∧
      ∀ v, Summarizes O bot val (fun u => mask u = true ∧ s.inside u v) (result v) := by
  let descend : Node → Summary X :=
    List.rec ⟨bot, false⟩ fun b path acc =>
      if b = s.near then acc
      else mergeSummary O (mergeSummary O acc (point bot val mask path.reverse))
        (sub (path.reverse ++ [s.near]))
  let out (v : Node) := descend v.reverse
  let mid (v : Node) := mergeSummary O (out v) (point bot val mask v)
  let result (v : Node) := mergeSummary O (out v) (sub (v ++ [s.near]))
  have step (v : Node) (b : Bool) : out (v ++ [b]) =
      if b = s.near then out v else mergeSummary O (mid v) (sub (v ++ [s.near])) := by
    simp [out, descend, mid, List.reverse_append]
  have near (v : Node) : out (v ++ [s.near]) = out v := by rw [step, ite_eq_left rfl]
  have far (v : Node) : Merge O (mid v) (sub (v ++ [s.near])) (out (v ++ [!s.near])) := by
    have ne : (!s.near) ≠ s.near := by cases s <;> decide
    rw [step, ite_eq_right ne]
    exact mergeSummary_spec O _ _
  exact ⟨out, mid, result, rfl, near, fun _ => mergeSummary_spec O _ _, far,
    fun _ => mergeSummary_spec O _ _,
    inorderSummary O bot val s mask below sub out mid result hSub rfl near
      (fun _ => mergeSummary_spec O _ _) far (fun _ => mergeSummary_spec O _ _)⟩

/-- An exact masked subtree bound and a valid terminating attainment flag
supply the descendant summaries consumed by the inorder recurrence. -/
theorem subtreeSummary (mask : Node → Bool) (below : ∀ u, O.le bot (val u))
    (sub : Node → Summary X) (dir : Node → AttainDir)
    (hsub : ∀ v, IsSubtreeSup O (fun u => if mask u then val u else bot) v (sub v).bound)
    (hLocal : LocalAttainValid val (fun v => (sub v).bound) mask (fun v => (sub v).attained) dir)
    (hBuchi : AttainBuchi dir) :
    ∀ v, Summarizes O bot val (fun u => mask u = true ∧ InSubtree u v) (sub v) := by
  have hReal (v u : Node) (hu : InSubtree u v) (hm : mask u = true) : O.le (val u) (sub v).bound := by
    simpa only [hm, ite_true] using (hsub v).1 u hu
  have hStep (v : Node) (b : Bool) : O.le (sub (v ++ [b])).bound (sub v).bound := by
    apply (hsub (v ++ [b])).2
    rintro u ⟨w, rfl⟩
    exact (hsub v).1 _ ⟨b :: w, by simp [List.append_assoc]⟩
  intro v
  refine ⟨⟨?_, fun u hu => hReal v u hu.2 hu.1, ?_⟩, ?_⟩
  · have hv := (hsub v).1 v ⟨[], by simp⟩
    have hb : O.le bot (if mask v then val v else bot) := by
      cases hm : mask v
      · simp only [Bool.false_eq_true, ite_false]
        exact Or.inl rfl
      · simpa only [hm, ite_true] using below v
    exact le_trans O hb hv
  · intro t hbot ht
    apply (hsub v).2
    intro u hu
    cases hm : mask u
    · simpa only [hm, Bool.false_eq_true, ite_false] using hbot
    · simpa only [hm, ite_true] using ht u ⟨hm, hu⟩
  · have hh := attainment_buchi_iff O val (fun u => (sub u).bound) mask
      (fun u => (sub u).attained) dir hStep (fun u => hReal u u ⟨[], by simp⟩) hLocal hBuchi v
    refine hh.trans ⟨?_, ?_⟩
    · rintro ⟨w, hm, he⟩
      exact ⟨v ++ w, ⟨hm, ⟨w, rfl⟩⟩, he⟩
    · rintro ⟨u, ⟨hm, ⟨w, rfl⟩⟩, he⟩
      exact ⟨w, hm, he⟩

end FO2PO.TreeQueries

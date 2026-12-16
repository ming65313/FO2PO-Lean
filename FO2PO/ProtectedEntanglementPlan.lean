import FO2PO.ProtectedOrderPlan

/-! The B5 clauses forbid a failing coordinate on any required pair of
marked points. Only the earlier-to-later direction has to be checked. -/
namespace FO2PO.ProtectedEntanglementPlan

open NormalForm ModelPrep TreeQueries TreeQueryCompiler QueryAllocation
open ProtectedCutPlan MixedProtectedWitnesses MixedOrbitPruning
open ProtectedTargetPlan (Layout View code mask)
open Reconstruction

variable {s r m c k n : Nat}

def required (clauses : List (Clause k)) (a b : Fin k) : Bool :=
  (a == b && clauses.contains (.b5a a)) ||
    clauses.contains (.b5b a b) || clauses.contains (.b5b b a)

theorem required_comm (clauses : List (Clause k)) (a b : Fin k) :
    required clauses a b = required clauses b a := by
  by_cases e : a = b
  · subst b
    rfl
  · simp [required, beq_eq_false_iff_ne.mpr e, beq_eq_false_iff_ne.mpr (Ne.symm e), Bool.or_comm]

inductive Test (m n : Nat) where
  | types (earlier : Fin n)
  | cut (earlier : Fin n) (axis : Fin m) (earlierHi laterHi closed : Bool)
  deriving DecidableEq

def tests (m n : Nat) : List (Test m n) :=
  (List.finRange n).flatMap fun t =>
    .types t :: (List.finRange m).flatMap fun j =>
      [false, true].flatMap fun lh => [false, true].flatMap fun rh =>
        [false, true].map fun cl => .cut t j lh rh cl

private theorem mem_tests (test : Test m n) : test ∈ tests m n := by
  cases test with
  | types t =>
    exact List.mem_flatMap.mpr ⟨t, List.mem_finRange _, List.mem_cons_self ..⟩
  | cut t j lh rh closed =>
    have flag (b : Bool) : b ∈ [false, true] := by cases b <;> simp
    refine List.mem_flatMap.mpr ⟨t, List.mem_finRange _, List.mem_cons_of_mem _ ?_⟩
    exact List.mem_flatMap.mpr ⟨j, List.mem_finRange _, List.mem_flatMap.mpr
      ⟨lh, flag _, List.mem_flatMap.mpr ⟨rh, flag _, List.mem_map.mpr ⟨closed, flag _, rfl⟩⟩⟩⟩

abbrev Slots (m n : Nat) := (tests m n).length

theorem slots_eq (m n : Nat) : Slots m n = n * (1 + m * 8) := by
  simp [Slots, tests, List.length_flatMap, List.map_const', List.sum_replicate_nat, Nat.add_comm]

def request (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :
    Test m n → Request s r (Slots m n)
  | .types t => ⟨.side .before, false, fun _ _ => true, none, fun p _ => mask L T axes t p⟩
  | .cut t j lh rh closed =>
    ⟨.side .before, false, fun p _ => closed && !L.closed j rh p,
      some (L.boundary j lh, L.boundary j rh), fun p _ => mask L T axes t p && (L.closed j lh p == closed)⟩

def requests (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (j : Fin (Slots m n)) : Request s r (Slots m n) :=
  request L T axes (tests m n)[j.val]

theorem requests_readEarlier (L : Layout s r m c n) (T : Table k m c n)
    (axes : Fin m → Axis s r c) (j : Fin (Slots m n)) : ReadsEarlier (requests L T axes j) j := by
  unfold requests
  cases (tests m n)[j.val] <;> exact fun _ _ _ _ => ⟨rfl, rfl⟩

def queries (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c) :=
  QueryAllocation.table (requests L T axes)

private def typeOrder (T : Table k m c n) (a b : Fin n) : Bool :=
  let x := T.label a
  let y := T.label b
  typeCheck (T.colors x.axis) (T.colors y.axis) x.above x.below y.above y.below

private def relevant (T : Table k m c n) (clauses : List (Clause k)) (b : Fin n)
    (test : Test m n) : Bool :=
  match test with
  | .types a =>
    required clauses (T.colors (T.label a).axis) (T.colors (T.label b).axis) && !typeOrder T a b
  | .cut a j lh rh _ =>
    required clauses (T.colors (T.label a).axis) (T.colors (T.label b).axis) &&
      ((lh == rh) || (lh && !rh && ((T.label a).axis == j || (T.label b).axis == j)))

def guards (L : Layout s r m c n) (T : Table k m c n) (axes : Fin m → Axis s r c)
    (clauses : List (Clause k)) : Guards s (Slots m n) where
  root _ _ := true
  node p bits :=
    match L.tag p with
    | none => true
    | some b => !(axes (T.label b).axis).labels.chain p ||
        (List.finRange (Slots m n)).all fun j =>
          !relevant T clauses b (tests m n)[j.val] || !(bits j).answer

section Semantics

variable {L : Layout s r m c n} {T : Table k m c n} {axes : Fin m → Axis s r c}
  {R : Node → Fin (States s (Slots m n))} {X : Node → Fin (Registers r (Slots m n)) → Node}

structure Verified (R : Node → Fin (States s (Slots m n)))
    (X : Node → Fin (Registers r (Slots m n)) → Node) : Prop where
  exact : TreeExtrema.Exact (TreeQueryCompiler.layout (queries L T axes)) X
  localRun : ∀ u, LocalRun (queries L T axes u) R X ∧ Breaks (queries L T axes u) R

private theorem types_iff (H : Verified (L := L) (T := T) (axes := axes) R X)
    (j : Fin (Slots m n)) (t : Fin n) (h : (tests m n)[j.val] = .types t) (v : Node) :
    answer (R v) j = true ↔ ∃ u, mask L T axes t (baseStates R u) = true ∧ treeLt u v := by
  have entry : queries L T axes j = existence (.side .before)
      (fun p => mask L T axes t (source p)) (storage j) := by
    rw [queries, QueryAllocation.table, requests, h]
    rfl
  simpa only [queries, QueryAllocation.table, query_answer_eq, Scope.contains, Side.inside, baseStates] using
    existence_answer_iff (.side .before) (fun p => mask L T axes t (source p)) (storage j) j
      entry (H.localRun j).1 (H.localRun j).2 H.exact v

private theorem cut_iff (H : Verified (L := L) (T := T) (axes := axes) R X)
    (f : Fin (Slots m n)) (t : Fin n) (j : Fin m) (lh rh cl : Bool)
    (h : (tests m n)[f.val] = .cut t j lh rh cl) (v : Node) :
    answer (R v) f = true ↔
      ∃ u, mask L T axes t (baseStates R u) = true ∧ treeLt u v ∧
        L.closed j lh (baseStates R u) = cl ∧
        ¬ (code L (baseStates R) (baseValues X) j lh u).LE (code L (baseStates R) (baseValues X) j rh v) := by
  have entry : queries L T axes f = { storage f with
      scope := .side .before
      lower := false
      weak := fun p => cl && !L.closed j rh (source p)
      value := original (Slots m n) (L.boundary j lh)
      threshold := original (Slots m n) (L.boundary j rh)
      mask := fun p => mask L T axes t (source p) && (L.closed j lh (source p) == cl) } := by
    rw [queries, QueryAllocation.table, requests, h]
    rfl
  have sem := query_answer_iff f (H.localRun f).1 (H.localRun f).2 H.exact v
  rw [show (queries L T axes f).answer (R v) = answer (R v) f from query_answer_eq _ _ _, entry] at sem
  refine sem.trans (exists_congr fun u => ?_)
  simp only [Bool.and_eq_true, beq_iff_eq, Scope.contains, Side.inside, orientedOrder, Bool.false_eq_true,
    ite_false]
  have cmp := ProtectedOrderPlan.invalid_code_iff
    (code L (baseStates R) (baseValues X) j lh u) (code L (baseStates R) (baseValues X) j rh v)
  change (if L.closed j lh (source (R u)) && !L.closed j rh (source (R v)) then
      treeAxisOrder.le (X v (original (Slots m n) (L.boundary j rh)))
        (X u (original (Slots m n) (L.boundary j lh)))
    else treeLt (X v (original (Slots m n) (L.boundary j rh)))
        (X u (original (Slots m n) (L.boundary j lh)))) ↔ _ at cmp
  simp only [Bool.and_eq_true] at cmp
  exact ⟨fun ⟨⟨hm, hc⟩, lt, bad⟩ => ⟨hm, lt, hc, cmp.mp (hc.symm ▸ bad)⟩,
    fun ⟨hm, lt, hc, bad⟩ => ⟨⟨hm, hc⟩, lt, hc ▸ cmp.mpr bad⟩⟩

private theorem guard_false {clauses : List (Clause k)} (b : Fin n) (v : Node)
    (ht : L.tag (baseStates R v) = some b) (hm : (axes (T.label b).axis).labels.chain (baseStates R v) = true)
    (hg : (guards L T axes clauses).node (source (R v)) (annotation (R v)) = true)
    (f : Fin (Slots m n)) (rel : relevant T clauses b (tests m n)[f.val] = true) :
    answer (R v) f = false := by
  change ((guards L T axes clauses).node (baseStates R v) (annotation (R v))) = true at hg
  simp only [guards, ht, hm, Bool.not_true, Bool.false_or, List.all_eq_true] at hg
  have result := hg f (List.mem_finRange _)
  simpa [rel, answer] using result

theorem comparable (H : Verified (L := L) (T := T) (axes := axes) R X)
    {F : Family k axes (baseStates R)} (W : View L T axes (baseStates R) (baseValues X) F)
    (forced : Fin k → Fin k → Prop) (clauses : List (Clause k))
    (hprec : ∀ i j (a : Point axes (baseStates R) i) (b : Point axes (baseStates R) j),
      treeLt a.val b.val → treeLt (F.profile i a).prec (F.profile j b).prec)
    (guard : ∀ v, (guards L T axes clauses).node (source (R v)) (annotation (R v)) = true)
    (i j : Fin m) (a : Point axes (baseStates R) i) (b : Point axes (baseStates R) j)
    (need : required clauses (F.profile i a).color (F.profile j b).color = true)
    (lt : treeLt a.val b.val) :
    (F.data forced).Q (.inr ⟨i, a⟩) (.inr ⟨j, b⟩) := by
  let t := W.tag i a
  let v := W.tag j b
  have ht : (T.label t).axis = i := W.axis i a
  have hv : (T.label v).axis = j := W.axis j b
  have maskA : mask L T axes t (baseStates R a.val) = true := by
    simp [mask, t, W.tagged, W.axis, a.property]
  have markedB : (axes (T.label v).axis).labels.chain (baseStates R b.val) = true := by
    rw [hv]
    exact b.property
  have tagB : L.tag (baseStates R b.val) = some v := W.tagged j b
  have colorA : T.colors (T.label t).axis = (F.profile i a).color := by rw [ht, W.colors, F.color_eq]
  have colorB : T.colors (T.label v).axis = (F.profile j b).color := by rw [hv, W.colors, F.color_eq]
  have req : required clauses (T.colors (T.label t).axis) (T.colors (T.label v).axis) = true := by
    rwa [colorA, colorB]
  have types : typeOrder T t v = true := by
    obtain ⟨z, hz, eq⟩ := List.getElem_of_mem (mem_tests (.types (m := m) t))
    let z' : Fin (Slots m n) := ⟨z, hz⟩
    cases e : typeOrder T t v
    · have rel : relevant T clauses v (tests m n)[z'.val] = true := by
        change relevant T clauses v (tests m n)[z] = true
        simp [eq, relevant, req, e]
      have absent := guard_false v b.val tagB markedB (guard b.val) z' rel
      have found := (types_iff H z' t eq b.val).mpr ⟨a.val, maskA, lt⟩
      simp [found] at absent
    · rfl
  have typeRelation : (F.data forced).P (.inr ⟨i, a⟩) (.inr ⟨j, b⟩) := by
    unfold typeOrder at types
    rw [typeCheck_iff, colorA, colorB, ← W.above i a, ← W.above j b, ← W.below i a, ← W.below j b] at types
    exact types
  have cuts (f : Fin m) (lh rh : Bool)
      (needed : ((lh == rh) || (lh && !rh && ((T.label t).axis == f || (T.label v).axis == f))) = true) :
      Included (if lh then (F.profile i a).hi f else (F.profile i a).lo f).val
        (if rh then (F.profile j b).hi f else (F.profile j b).lo f).val := by
    let cl := L.closed f lh (baseStates R a.val)
    obtain ⟨z, hz, eq⟩ := List.getElem_of_mem (mem_tests (.cut t f lh rh cl))
    let z' : Fin (Slots m n) := ⟨z, hz⟩
    have rel : relevant T clauses v (tests m n)[z'.val] = true := by
      change relevant T clauses v (tests m n)[z] = true
      simp [eq, relevant, req, needed]
    have absent := guard_false v b.val tagB markedB (guard b.val) z' rel
    have le : (code L (baseStates R) (baseValues X) f lh a.val).LE
        (code L (baseStates R) (baseValues X) f rh b.val) := by
      classical
      apply Classical.byContradiction
      intro hn
      have found := (cut_iff H z' t f lh rh cl eq b.val).mpr ⟨a.val, maskA, lt, rfl, hn⟩
      simp [found] at absent
    exact fun {p} hp => (W.cut j b f rh p).mpr
      (CutEncoding.Code.includes_mono le ((W.cut i a f lh p).mp hp))
  refine ⟨typeRelation, fun f => ⟨cuts f false false rfl, cuts f true true rfl⟩,
    ⟨?_, ?_⟩, hprec i j a b lt⟩
  · intro f eq
    have e : i = f := Option.some.inj eq
    exact cuts f true false (by simp [ht, e])
  · intro f eq
    have e : j = f := Option.some.inj eq
    exact cuts f true false (by simp [hv, e])

set_option maxHeartbeats 700000 in
theorem guards_of_comparable (H : Verified (L := L) (T := T) (axes := axes) R X)
    {F : Family k axes (baseStates R)} (W : View L T axes (baseStates R) (baseValues X) F)
    (forced : Fin k → Fin k → Prop) (clauses : List (Clause k))
    (ordered : ∀ i j (a : Point axes (baseStates R) i) (b : Point axes (baseStates R) j),
      treeLt a.val b.val → required clauses (F.profile i a).color (F.profile j b).color = true →
      (F.data forced).Q (.inr ⟨i, a⟩) (.inr ⟨j, b⟩))
    (codes : ∀ i j (a : Point axes (baseStates R) i) (b : Point axes (baseStates R) j) f lh rh,
      Included (if lh then (F.profile i a).hi f else (F.profile i a).lo f).val
        (if rh then (F.profile j b).hi f else (F.profile j b).lo f).val →
      (code L (baseStates R) (baseValues X) f lh a.val).LE
        (code L (baseStates R) (baseValues X) f rh b.val)) :
    ∀ v, (guards L T axes clauses).node (source (R v)) (annotation (R v)) = true := by
  classical
  intro v
  change (guards L T axes clauses).node (baseStates R v) (annotation (R v)) = true
  cases ht : L.tag (baseStates R v) with
  | none => simp [guards, ht]
  | some b =>
    let j := (T.label b).axis
    cases hv : (axes j).labels.chain (baseStates R v) with
    | false => simp [guards, ht, show (axes (T.label b).axis).labels.chain (baseStates R v) = false from hv]
    | true =>
      let p : Point axes (baseStates R) j := ⟨v, hv⟩
      have tag : W.tag j p = b := Option.some.inj ((W.tagged j p).symm.trans ht)
      have Q (t : Fin n) (u : Node) (maskU : mask L T axes t (baseStates R u) = true)
          (lt : treeLt u v)
          (need : required clauses (T.colors (T.label t).axis) (T.colors j) = true) :
          ∃ a : Point axes (baseStates R) (T.label t).axis, W.tag _ a = t ∧ a.val = u ∧
            (F.data forced).Q (.inr ⟨_, a⟩) (.inr ⟨j, p⟩) := by
        obtain ⟨a, ha, rfl⟩ := (W.mask_iff t u).mp maskU
        refine ⟨a, ha, rfl, ordered _ _ a p lt ?_⟩
        simpa only [F.color_eq, ← W.colors] using need
      simp only [guards, ht, show (axes (T.label b).axis).labels.chain (baseStates R v) = true from hv,
        Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_finRange, true_implies]
      intro f
      by_cases rel : relevant T clauses b (tests m n)[f.val] = true
      · simp only [rel, Bool.not_true, Bool.false_or]
        apply (show (!answer (R v) f) = true ↔ ¬ answer (R v) f = true by
          cases answer (R v) f <;> decide).mpr
        intro hit
        cases eq : (tests m n)[f.val] with
        | types t =>
          rw [eq] at rel
          obtain ⟨req, bad⟩ := Bool.and_eq_true_iff.mp rel
          obtain ⟨u, hu, lt⟩ := (types_iff H f t eq v).mp hit
          obtain ⟨a, ta, _, ok⟩ := Q t u hu lt req
          have types : typeOrder T t b = true := by
            have aa := W.above (T.label t).axis a
            have ba := W.below (T.label t).axis a
            have ab := W.above j p
            have bb := W.below j p
            rw [ta] at aa ba
            rw [tag] at ab bb
            unfold typeOrder
            rw [typeCheck_iff, W.colors, ← F.color_eq (T.label t).axis a, ← F.color_eq j p,
              ← aa, ← ab, ← ba, ← bb]
            exact ok.1
          simp [types] at bad
        | cut t i lh rh cl =>
          rw [eq] at rel
          obtain ⟨req, needed⟩ := Bool.and_eq_true_iff.mp rel
          obtain ⟨u, hu, lt, _, bad⟩ := (cut_iff H f t i lh rh cl eq v).mp hit
          obtain ⟨a, _, ha, ok⟩ := Q t u hu lt req
          apply bad
          rw [← ha]
          apply codes _ _ a p i lh rh
          cases lh <;> cases rh
          · exact (ok.2.1 i).1
          · simp at needed
          · have side : (T.label t).axis = i ∨ j = i := by
              simpa [j] using needed
            exact side.elim (fun h => ok.2.2.1.1 i (congrArg some h))
              (fun h => ok.2.2.1.2 i (congrArg some h))
          · exact (ok.2.1 i).2
      · have h : relevant T clauses b (tests m n)[f.val] = false := by simpa only [Bool.not_eq_true] using rel
        simp [h]

end Semantics

end FO2PO.ProtectedEntanglementPlan

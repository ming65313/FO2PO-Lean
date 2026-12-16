import FO2PO.CountableOrderCompletion
import FO2PO.QueryAllocation

/-! Completeness of the register and annotation allocation for filtered
queries whose semantic answer bits have already been specified. -/
namespace FO2PO.TreeQueryRealization

open CountableOrderCompletion TreeQueries TreeQueryCompiler TreeRegisters QueryAllocation OrbitPairs ModelPrep

private theorem bounded_subtrees (V : Node → DataValue) (lo hi : DataValue)
    (lower : ∀ u, order.le lo (V u)) (upper : ∀ u, order.le (V u) hi) :
    ∃ (L H : Node → DataValue),
      ∀ u, IsSubtreeSup (orientedOrder true order) V u (L u) ∧
        IsSubtreeSup order V u (H u) := by
  classical
  let S (u : Node) (x : DataValue) := ∃ t, InSubtree t u ∧ V t = x
  have nonempty (u : Node) : ∃ x, S u x := ⟨V u, u, ⟨[], by simp⟩, rfl⟩
  have hasInf (u : Node) := exists_inf (nonempty u) ⟨lo, by
    rintro _ ⟨t, _, rfl⟩
    exact lower t⟩
  have hasSup (u : Node) := exists_sup (nonempty u) ⟨hi, by
    rintro _ ⟨t, _, rfl⟩
    exact upper t⟩
  refine ⟨fun u => Classical.choose (hasInf u), fun u => Classical.choose (hasSup u), ?_⟩
  intro u
  obtain ⟨infBound, infGreatest⟩ := Classical.choose_spec (hasInf u)
  obtain ⟨supBound, supLeast⟩ := Classical.choose_spec (hasSup u)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro t ht
    exact (infBound _ ⟨t, ht, rfl⟩).elim (fun e => Or.inl e.symm) Or.inr
  · intro x bounds
    have bound (a : DataValue) (ha : S u a) : order.le x a := by
      obtain ⟨t, ht, rfl⟩ := ha
      exact (bounds t ht).elim (fun e => Or.inl e.symm) Or.inr
    exact (infGreatest x bound).elim (fun e => Or.inl e.symm) Or.inr
  · intro t ht
    exact supBound _ ⟨t, ht, rfl⟩
  · intro x bounds
    apply supLeast
    rintro _ ⟨t, ht, rfl⟩
    exact bounds t ht

private def entryBit (dir : Node → AttainDir) (u : Node) : Bool :=
  match u.reverse with
  | [] => true
  | b :: rest => !followsDir (dir rest.reverse) b

@[simp] private theorem entryBit_child (dir : Node → AttainDir) (u : Node) (b : Bool) :
    entryBit dir (u ++ [b]) = !followsDir (dir u) b := by
  simp [entryBit, List.reverse_append]

private def HasAnswer (O : AxisOrder DataValue) (scope : Scope) (mask weak : Node → Bool)
    (val threshold : Node → DataValue) (u : Node) : Prop :=
  ∃ t, mask t = true ∧ scope.contains u t ∧
    if weak u then O.le (threshold u) (val t) else O.lt (threshold u) (val t)

private theorem answer_of_summary (O : AxisOrder DataValue) (scope : Scope)
    (bot : DataValue) (mask weak : Node → Bool) (val threshold : Node → DataValue)
    (u : Node) (tBound : O.le bot (threshold u)) (result : Summary DataValue)
    (summary : Summarizes O bot val (fun t => mask t = true ∧ scope.contains u t) result) :
    HasAnswer O scope mask weak val threshold u ↔
      O.lt (threshold u) result.bound ∨
        (weak u = true ∧ threshold u = result.bound ∧ result.attained = true) := by
  cases h : weak u
  · simpa only [HasAnswer, h, Bool.false_eq_true, ite_false, false_and, or_false, and_assoc] using
      (summary.strictQuery O bot val _ tBound).symm
  · simpa only [HasAnswer, h, ite_true, true_and, and_assoc] using
      (summary.weakQuery O bot val _ tBound).symm

private theorem interval_step {lo hi : DataValue} {a b : Summary DataValue}
    (ha : order.le lo a.bound ∧ order.le a.bound hi)
    (hb : order.le lo b.bound ∧ order.le b.bound hi)
    {O : AxisOrder DataValue} {out : Summary DataValue} (merge : Merge O a b out) :
    order.le lo out.bound ∧ order.le out.bound hi :=
  merge.selected.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)

private structure Computed (scope : Scope) (lower : Bool) (bot : DataValue)
    (mask weak : Node → Bool) (val threshold : Node → DataValue) where
  lo : Node → DataValue
  hi : Node → DataValue
  subHit : Node → Bool
  outside : Node → Summary DataValue
  intermediate : Node → Summary DataValue
  result : Node → Summary DataValue
  dir : Node → AttainDir
  exactBounds : ∀ u,
    IsSubtreeSup (orientedOrder true order) (fun t => if mask t then val t else bot) u (lo u) ∧
    IsSubtreeSup order (fun t => if mask t then val t else bot) u (hi u)
  scopeRun : ScopeRun (orientedOrder lower order) scope bot val mask
    (fun u => ⟨if lower then lo u else hi u, subHit u⟩) outside intermediate result
  pointer : LocalAttainValid val (fun u => if lower then lo u else hi u) mask subHit dir
  buchi : AttainBuchi dir
  answers : ∀ u, HasAnswer (orientedOrder lower order) scope mask weak val threshold u ↔
    (orientedOrder lower order).lt (threshold u) (result u).bound ∨
      (weak u = true ∧ threshold u = (result u).bound ∧ (result u).attained = true)

private def Computed.Bounded {scope lower bot mask weak val threshold}
    (C : Computed scope lower bot mask weak val threshold) (lo hi : DataValue) : Prop :=
  ∀ u, (order.le lo (C.lo u) ∧ order.le (C.lo u) hi) ∧
    (order.le lo (C.hi u) ∧ order.le (C.hi u) hi) ∧
    (order.le lo (C.outside u).bound ∧ order.le (C.outside u).bound hi) ∧
    (order.le lo (C.intermediate u).bound ∧ order.le (C.intermediate u).bound hi) ∧
    (order.le lo (C.result u).bound ∧ order.le (C.result u).bound hi)

private theorem exists_computed (scope : Scope) (lower : Bool) (bot lo hi : DataValue)
    (mask weak : Node → Bool) (val threshold : Node → DataValue)
    (valBound : ∀ u, order.le lo (val u) ∧ order.le (val u) hi)
    (botBound : order.le lo bot ∧ order.le bot hi)
    (value : ∀ u, (orientedOrder lower order).le bot (val u))
    (thresholdBound : ∀ u, (orientedOrder lower order).le bot (threshold u)) :
    ∃ C : Computed scope lower bot mask weak val threshold, C.Bounded lo hi := by
  let masked (t : Node) := if mask t then val t else bot
  have delimited (u : Node) : order.le lo (masked u) ∧ order.le (masked u) hi := by
    unfold masked
    split
    · exact valBound u
    · exact botBound
  obtain ⟨L, H, bounds⟩ := bounded_subtrees masked lo hi
    (fun u => (delimited u).1) (fun u => (delimited u).2)
  have le_trans {x y z : DataValue} (h : order.le x y) (h' : order.le y z) : order.le x z :=
    h.elim (fun e => e ▸ h') (fun ht => Or.inr (order.lt_of_lt_le ht h'))
  have flip {x y : DataValue} : (orientedOrder true order).le x y ↔ order.le y x :=
    or_congr ⟨Eq.symm, Eq.symm⟩ Iff.rfl
  let enclosed (x : DataValue) := order.le lo x ∧ order.le x hi
  have loRange (u : Node) : enclosed (L u) :=
    ⟨flip.mp ((bounds u).1.2 lo (fun t _ => flip.mpr (delimited t).1)),
      le_trans (flip.mp ((bounds u).1.1 u ⟨[], by simp⟩)) (delimited u).2⟩
  have hiRange (u : Node) : enclosed (H u) :=
    ⟨le_trans (delimited u).1 ((bounds u).2.1 u ⟨[], by simp⟩),
      (bounds u).2.2 hi (fun t _ => (delimited t).2)⟩
  let O := orientedOrder lower order
  let extremum (u : Node) := if lower then L u else H u
  have exactSub (u : Node) : IsSubtreeSup O masked u (extremum u) := by
    cases lower
    · exact (bounds u).2
    · exact (bounds u).1
  have mono (u : Node) (b : Bool) : O.le (extremum (u ++ [b])) (extremum u) := by
    apply (exactSub (u ++ [b])).2
    rintro _ ⟨tail, rfl⟩
    exact (exactSub u).1 _ ⟨b :: tail, by simp [List.append_assoc]⟩
  have actual (u : Node) (h : mask u = true) : O.le (val u) (extremum u) := by
    have ht := (exactSub u).1 u ⟨[], by simp⟩
    simpa [masked, h] using ht
  obtain ⟨hit, dir, pointer, buchi, _⟩ := exists_attainment_buchi O val extremum mask mono actual
  let sub (u : Node) : Summary DataValue := ⟨extremum u, hit u⟩
  have subRange (u : Node) : enclosed (sub u).bound := by
    cases lower
    · exact hiRange u
    · exact loRange u
  have hSub := subtreeSummary O bot val mask value sub dir exactSub pointer buchi
  have scopeData : ∃ out mid result : Node → Summary DataValue,
      ScopeRun O scope bot val mask sub out mid result ∧
      (∀ u, enclosed (out u).bound ∧ enclosed (mid u).bound ∧ enclosed (result u).bound) ∧
      ∀ u, Summarizes O bot val (fun t => mask t = true ∧ scope.contains u t) (result u) := by
    cases scope with
    | whole =>
      refine ⟨fun _ => ⟨bot, false⟩, fun _ => ⟨bot, false⟩, fun _ => sub [], fun _ => rfl,
        fun _ => ⟨botBound, botBound, subRange []⟩, fun u => ?_⟩
      exact Summarizes.congr O bot val (hSub []) fun t =>
        and_congr_right fun _ => ⟨fun _ => trivial, fun _ => ⟨t, rfl⟩⟩
    | side side =>
      obtain ⟨out, mid, result, root, near, midOk, far, resultOk, summary⟩ :=
        exists_inorderSummary O bot val side mask value sub hSub
      have pointRange (u : Node) : enclosed (point bot val mask u).bound := by
        unfold point
        split
        · exact valBound u
        · exact botBound
      have outRange (u : Node) : enclosed (out u).bound := by
        refine list_snoc_ind (P := fun u => enclosed (out u).bound) ?_ ?_ u
        · rw [root]
          exact botBound
        · intro t b ht
          by_cases same : b = side.near
          · rwa [same, near]
          · have e : b = !side.near := by cases b <;> cases side <;> simp_all [Side.near]
            rw [e]
            exact interval_step (interval_step ht (pointRange t) (midOk t)) (subRange _) (far t)
      exact ⟨out, mid, result, ⟨root, near, midOk, far, resultOk⟩,
        fun u => ⟨outRange u, interval_step (outRange u) (pointRange u) (midOk u),
          interval_step (outRange u) (subRange _) (resultOk u)⟩, summary⟩
  obtain ⟨out, mid, result, scopeRun, enclosedScopes, hResult⟩ := scopeData
  exact ⟨⟨L, H, hit, out, mid, result, dir, bounds, scopeRun, pointer, buchi,
    fun u => answer_of_summary O scope bot mask weak val threshold u (thresholdBound u) _ (hResult u)⟩,
    fun u => ⟨loRange u, hiRange u, enclosedScopes u⟩⟩

/-- The expected answer of a request, given the bits read by its mask and
weak-comparison guard. Presence requests have no numeric operands. -/
def RequestAnswer (req : Request s r k) (q : Node → Fin s)
    (bits : Node → Fin k → Bool) (V : Node → Fin r → DataValue) (u : Node) : Prop :=
  let mask t := req.mask (q t) (bits t)
  match req.operands with
  | none => ∃ t, mask t = true ∧ req.scope.contains u t
  | some (v, w) => HasAnswer (orientedOrder req.lower order) req.scope mask
      (fun t => req.weak (q t) (bits t)) (fun t => V t v) (fun t => V t w) u

private theorem answer_congr {req : Request s r k} {i : Fin k} (reads : ReadsEarlier req i)
    (q : Node → Fin s) {a b : Node → Fin k → Bool}
    (agree : ∀ u j, j.val < i.val → a u j = b u j)
    (V : Node → Fin r → DataValue) (u : Node) :
    RequestAnswer req q a V u ↔ RequestAnswer req q b V u := by
  have mask : (fun t => req.mask (q t) (a t)) = (fun t => req.mask (q t) (b t)) :=
    funext fun t => (reads (q t) (a t) (b t) (agree t)).1
  have weak : (fun t => req.weak (q t) (a t)) = (fun t => req.weak (q t) (b t)) :=
    funext fun t => (reads (q t) (a t) (b t) (agree t)).2
  unfold RequestAnswer
  cases req.operands
  · exact iff_of_eq (congrArg (fun f : Node → Bool => ∃ t, f t = true ∧ req.scope.contains u t) mask)
  · rw [mask, weak]

theorem exists_answers_of_readsEarlier (requests : Fin k → Request s r k)
    (reads : ∀ i, ReadsEarlier (requests i) i) (q : Node → Fin s) (V : Node → Fin r → DataValue) :
    ∃ bits : Node → Fin k → Bool, ∀ i u, bits u i = true ↔ RequestAnswer (requests i) q bits V u := by
  classical
  let steps : Nat → Node → Fin k → Bool :=
    Nat.rec (fun _ _ => false) fun n old u i =>
      if i.val = n then decide (RequestAnswer (requests i) q old V u) else old u i
  have freeze {n m : Nat} (le : n ≤ m) (u : Node) (i : Fin k) (old : i.val < n) :
      steps m u i = steps n u i := by
    induction m with
    | zero =>
      have hn : n = 0 := by omega
      rw [hn]
    | succ m ih =>
      by_cases h : n = m + 1
      · subst n
        rfl
      · have next : n ≤ m := by omega
        have ne : i.val ≠ m := by omega
        change (if i.val = m then decide (RequestAnswer (requests i) q (steps m) V u) else steps m u i) = _
        rw [ite_eq_right ne]
        exact ih next
  refine ⟨steps k, fun i u => ?_⟩
  have step : steps (i.val + 1) u i = decide (RequestAnswer (requests i) q (steps i.val) V u) := by
    simp [steps]
  rw [freeze i.isLt u i (Nat.lt_succ_self _), step, decide_eq_true_eq]
  apply answer_congr (reads i)
  intro t j hj
  exact (freeze (Nat.le_of_lt i.isLt) t j hj).symm

private theorem order_endpoints (lower : Bool) {lo hi x : DataValue}
    (hx : order.le lo x ∧ order.le x hi) :
    (orientedOrder lower order).le (if lower then hi else lo) x := by
  cases lower
  · exact hx.1
  · exact hx.2.elim (fun e => Or.inl e.symm) Or.inr

set_option maxHeartbeats 750000 in
/-- Allocate annotations and registers over the complete data order. The
answer hypothesis permits masks that depend on other answers in the table. -/
theorem realize_requests (requests : Fin k → Request s r k) (q : Node → Fin s)
    (bits : Node → Fin k → Bool) (V : Node → Fin r → DataValue) (lo hi : DataValue)
    (bounds : order.le lo hi ∧ ∀ u j, order.le lo (V u j) ∧ order.le (V u j) hi)
    (answers : ∀ i u, bits u i = true ↔ RequestAnswer (requests i) q bits V u) :
    ∃ (p : Node → Fin (States s k)) (W : Node → Fin (Registers r k) → DataValue),
      baseStates p = q ∧ (∀ u j, W u (original k j) = V u j) ∧
      (∀ u i, answer (p u) i = bits u i) ∧
      Exact (layout (table requests)) W ∧
      (∀ i, LocalRunOver order (table requests i) p W ∧ Breaks (table requests i) p) ∧
      ∀ u j, order.le lo (W u j) ∧ order.le (W u j) hi := by
  classical
  let mask i u := (requests i).mask (q u) (bits u)
  let lower i := if (requests i).operands.isSome then (requests i).lower else false
  let bot i := if lower i then hi else lo
  let weak i u := if (requests i).operands.isSome then (requests i).weak (q u) (bits u) else true
  let value i u := ((requests i).operands.map fun pair => V u pair.1).getD (bot i)
  let threshold i u := ((requests i).operands.map fun pair => V u pair.2).getD (bot i)
  have botBounds (i : Fin k) : order.le lo (bot i) ∧ order.le (bot i) hi := by
    unfold bot
    split
    · exact ⟨bounds.1, Or.inl rfl⟩
    · exact ⟨Or.inl rfl, bounds.1⟩
  have valueBounds (i : Fin k) (u : Node) : order.le lo (value i u) ∧ order.le (value i u) hi := by
    cases h : (requests i).operands with
    | none => simpa [value, h] using botBounds i
    | some pair => simpa [value, h] using bounds.2 u pair.1
  have thresholdBounds (i : Fin k) (u : Node) :
      order.le lo (threshold i u) ∧ order.le (threshold i u) hi := by
    cases h : (requests i).operands with
    | none => simpa [threshold, h] using botBounds i
    | some pair => simpa [threshold, h] using bounds.2 u pair.2
  have existsData (i : Fin k) := exists_computed (requests i).scope (lower i) (bot i) lo hi
    (mask i) (weak i) (value i) (threshold i) (valueBounds i) (botBounds i)
    (fun u => order_endpoints (lower i) (valueBounds i u))
    (fun u => order_endpoints (lower i) (thresholdBounds i u))
  let data (i : Fin k) := Classical.choose (existsData i)
  let notes (u : Node) (i : Fin k) : Annotation :=
    ⟨(data i).dir u, (data i).subHit u, ((data i).outside u).attained,
      ((data i).intermediate u).attained, ((data i).result u).attained,
      bits u i, entryBit (data i).dir u⟩
  let p (u : Node) := state (q u) (notes u)
  let slots (u : Node) (i : Fin k) (j : Fin 7) : DataValue :=
    [bot i, (if mask i u then value i u else bot i), (data i).lo u, (data i).hi u,
      ((data i).outside u).bound, ((data i).intermediate u).bound, ((data i).result u).bound][j.val]'j.isLt
  let W (u : Node) := valuation (V u) (slots u)
  have base : baseStates p = q := funext fun u => source_state _ _
  have raw (u : Node) (j : Fin r) : W u (original k j) = V u j := valuation_original ..
  have added (u : Node) (i : Fin k) (j : Fin 7) : W u (register r i j) = slots u i j :=
    valuation_register ..
  have note (u : Node) (i : Fin k) : annotation (p u) i = notes u i := annotation_state _ _ _
  have bit (u : Node) (i : Fin k) : answer (p u) i = bits u i := by simp only [answer, note, notes]
  have sourceAt (u : Node) : source (p u) = q u := source_state _ _
  have answersAt (u : Node) : answer (p u) = bits u := funext (bit u)
  have filter (u : Node) (i : Fin k) : (table requests i).mask (p u) = mask i u := by
    cases h : (requests i).operands <;>
      simp [table, query, h, existence, mask, sourceAt, answersAt]
  have direction (i : Fin k) : (table requests i).lower = lower i := by
    cases h : (requests i).operands <;> simp [table, query, h, existence, lower]
  have scope (i : Fin k) : (table requests i).scope = (requests i).scope := by
    cases h : (requests i).operands <;> simp [table, query, h, existence]
  have isWeak (u : Node) (i : Fin k) : (table requests i).weak (p u) = weak i u := by
    cases h : (requests i).operands <;> simp [table, query, h, existence, weak, sourceAt, answersAt]
  have fields (i : Fin k) :
      (table requests i).sentinel = register r i 0 ∧ (table requests i).masked = register r i 1 ∧
      (table requests i).subtreeLo = register r i 2 ∧ (table requests i).subtreeHi = register r i 3 ∧
      (table requests i).outside = register r i 4 ∧ (table requests i).intermediate = register r i 5 ∧
      (table requests i).result = register r i 6 := by
    cases h : (requests i).operands <;> simp [table, query, h, existence, storage]
  have flags (u : Node) (i : Fin k) :
      (table requests i).subtreeHit (p u) = (data i).subHit u ∧
      (table requests i).outsideHit (p u) = ((data i).outside u).attained ∧
      (table requests i).intermediateHit (p u) = ((data i).intermediate u).attained ∧
      (table requests i).resultHit (p u) = ((data i).result u).attained ∧
      (table requests i).pointer (p u) = (data i).dir u ∧
      (table requests i).entryBreak (p u) = entryBit (data i).dir u := by
    cases h : (requests i).operands <;> simp [table, query, h, existence, storage, note, notes]
  have dataValue (u : Node) (i : Fin k) : W u (table requests i).value = value i u := by
    cases h : (requests i).operands <;> simp [table, query, h, existence, storage, value, raw, added, slots]
  have thresholdValue (u : Node) (i : Fin k) : W u (table requests i).threshold = threshold i u := by
    cases h : (requests i).operands <;> simp [table, query, h, existence, storage, threshold, raw, added, slots]
  have answered (i : Fin k) (u : Node) :
      bits u i = true ↔ HasAnswer (orientedOrder (lower i) order) (requests i).scope
        (mask i) (weak i) (value i) (threshold i) u := by
    rw [answers]
    cases h : (requests i).operands with
    | none =>
      simp only [RequestAnswer, HasAnswer, h, mask, value, threshold, weak, Option.isSome_none,
        Option.map_none, Option.getD_none, Bool.false_eq_true, ite_false, ite_true]
      exact exists_congr fun _ => and_congr_right fun _ =>
        ⟨fun h => ⟨h, Or.inl rfl⟩, And.left⟩
    | some a => simp [RequestAnswer, h, lower, weak, value, threshold, mask]
  refine ⟨p, W, base, raw, bit, ?_, ?_, ?_⟩
  · intro i u
    obtain ⟨_, masked, low, high, _, _, _⟩ := fields i
    have ex := (data i).exactBounds u
    simp only [layout, masked, low, high, added]
    change IsSubtreeSup order (fun t => if mask i t then value i t else bot i) u ((data i).hi u) ∧ _
    refine ⟨ex.2, ?_, ?_⟩
    · intro t ht
      exact (ex.1.1 t ht).elim (fun e => Or.inl e.symm) Or.inr
    · intro x hx
      have h (t : Node) (ht : InSubtree t u) :
          (orientedOrder true order).le (if mask i t then value i t else bot i) x :=
        (hx t ht).elim (fun e => Or.inl e.symm) Or.inr
      exact (ex.1.2 x h).elim (fun e => Or.inl e.symm) Or.inr
  · intro i
    obtain ⟨sent, masked, low, high, out, mid, res⟩ := fields i
    have f (u : Node) := flags u i
    have pointer (u : Node) := (f u).2.2.2.2.1
    have entry (u : Node) (b : Bool) : entryValid (table requests i) (p u) (p (u ++ [b])) b := by
      rw [entryValid, pointer u, (f (u ++ [b])).2.2.2.2.2, entryBit_child]
    have dataBound (u : Node) : W u (table requests i).bound = if lower i then (data i).lo u else (data i).hi u := by
      rw [Query.bound, direction, low, high]
      by_cases h : lower i = true
      · rw [ite_eq_left h, ite_eq_left h, added]
        rfl
      · rw [ite_eq_right h, ite_eq_right h, added]
        rfl
    refine ⟨localRun_of_summaries order (table requests i) p W (bot i) ?_ ?_ ?_ ?_ ?_ entry ?_ ?_,
      breaks_of_pointer entry (by simpa only [pointer] using (data i).buchi)⟩
    · intro u
      rw [sent, added]
      rfl
    · intro u
      rw [masked, added, filter, dataValue]
      rfl
    · intro u
      rw [direction, dataValue]
      exact order_endpoints _ (valueBounds i u)
    · intro u
      rw [direction, thresholdValue]
      exact order_endpoints _ (thresholdBounds i u)
    · simpa only [dataValue, dataBound, filter, fun u => (f u).1, pointer] using (data i).pointer
    · simp only [direction, scope, dataValue, filter, dataBound, fun u => (f u).1, out, mid, res, added,
        fun u => (f u).2.1, fun u => (f u).2.2.1, fun u => (f u).2.2.2.1]
      exact (data i).scopeRun
    · intro u
      have e : (table requests i).answer (p u) = answer (p u) i := query_answer_eq _ _ _
      rw [e, bit, isWeak, direction, thresholdValue, res, added, (f u).2.2.2.1]
      exact (answered i u).trans ((data i).answers u)
  · intro u j
    unfold W valuation
    split
    · exact bounds.2 _ _
    · rename_i h
      let i : Fin k := ⟨(j.val - r) / 7, by
        have hj := j.isLt
        change j.val < r + k * 7 at hj
        omega⟩
      change order.le lo (slots u i _) ∧ order.le (slots u i _) hi
      let t : Fin 7 := ⟨(j.val - r) % 7, Nat.mod_lt _ (by decide)⟩
      change order.le lo (slots u i t) ∧ order.le (slots u i t) hi
      have all : ∀ t : Fin 7, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by decide
      have stored := Classical.choose_spec (existsData i) u
      rcases all t with h0 | h1 | h2 | h3 | h4 | h5 | h6
      · rw [h0]; exact botBounds i
      · rw [h1]
        change order.le lo (if mask i u then value i u else bot i) ∧
          order.le (if mask i u then value i u else bot i) hi
        by_cases m : mask i u = true
        · simp only [m, ite_true]; exact valueBounds i u
        · rw [ite_eq_right m]; exact botBounds i
      · rw [h2]; exact stored.1
      · rw [h3]; exact stored.2.1
      · rw [h4]; exact stored.2.2.1
      · rw [h5]; exact stored.2.2.2.1
      · rw [h6]; exact stored.2.2.2.2

/-- A semantic answer table has an exact annotated realization in the
register order used by the automata. Base comparisons are preserved even
when a value or a subtree bound is an unachieved limit. -/
theorem realize_tree_requests (requests : Fin k → Request s r k) (q : Node → Fin s)
    (bits : Node → Fin k → Bool) (V : Node → Fin r → DataValue) (lo hi : DataValue)
    (bounds : order.le lo hi ∧ ∀ u j, order.le lo (V u j) ∧ order.le (V u j) hi)
    (answers : ∀ i u, bits u i = true ↔ RequestAnswer (requests i) q bits V u) :
    ∃ (p : Node → Fin (States s k)) (W : Node → Fin (Registers r k) → Node),
      baseStates p = q ∧ (∀ u i, answer (p u) i = bits u i) ∧
      (∀ u i v j, V u i = V v j ↔ baseValues W u i = baseValues W v j) ∧
      (∀ u i v j, order.lt (V u i) (V v j) ↔ treeLt (baseValues W u i) (baseValues W v j)) ∧
      TreeExtrema.Exact (layout (table requests)) W ∧
      (∀ i, LocalRun (table requests i) p W ∧ Breaks (table requests i) p) ∧
      ∃ atValue : Node → DataValue,
        (∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y)) ∧
        ∀ u i, atValue (baseValues W u i) = V u i := by
  obtain ⟨p, X, base, originalV, bit, ex, checks, _⟩ :=
    realize_requests requests q bits V lo hi bounds answers
  obtain ⟨W, eq, lt, exactBounds, atValue, atOrder, restored⟩ := recode_registers X
  refine ⟨p, W, base, bit, ?_, ?_, exactBounds _ ex, fun i => ⟨?_, (checks i).2⟩, atValue, atOrder, ?_⟩
  · intro u i v j
    simpa only [originalV, baseValues] using eq u (original k i) v (original k j)
  · intro u i v j
    simpa only [originalV, baseValues] using lt u (original k i) v (original k j)
  · exact (localRun_transport order treeAxisOrder (table requests i) p X W eq lt).mp (checks i).1
  · intro u i
    exact (restored u (original k i)).trans (originalV u i)

/-- The common case where query dependencies follow the slot order. -/
theorem realize_ordered_requests (requests : Fin k → Request s r k)
    (reads : ∀ i, ReadsEarlier (requests i) i) (q : Node → Fin s)
    (V : Node → Fin r → DataValue) (lo hi : DataValue)
    (bounds : order.le lo hi ∧ ∀ u j, order.le lo (V u j) ∧ order.le (V u j) hi) :
    ∃ (p : Node → Fin (States s k)) (W : Node → Fin (Registers r k) → Node),
      baseStates p = q ∧
      (∀ u i v j, V u i = V v j ↔ baseValues W u i = baseValues W v j) ∧
      (∀ u i v j, order.lt (V u i) (V v j) ↔ treeLt (baseValues W u i) (baseValues W v j)) ∧
      TreeExtrema.Exact (layout (table requests)) W ∧
      (∀ i, LocalRun (table requests i) p W ∧ Breaks (table requests i) p) ∧
      ∃ atValue : Node → DataValue,
        (∀ x y, treeLt x y ↔ order.lt (atValue x) (atValue y)) ∧
        ∀ u i, atValue (baseValues W u i) = V u i := by
  obtain ⟨bits, answers⟩ := exists_answers_of_readsEarlier requests reads q V
  obtain ⟨p, W, base, _, eq, lt, he, run, code⟩ := realize_tree_requests requests q bits V lo hi bounds answers
  exact ⟨p, W, base, eq, lt, he, run, code⟩

end FO2PO.TreeQueryRealization

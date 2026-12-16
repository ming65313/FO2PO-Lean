import FO2PO.GuardedPending
import FO2PO.GuardedReserve
import FO2PO.GuardedIndexValidation

/-! Check the prefix formula structure after tokenization. From right to
left, each token uses its operands' complete trees and contributes one tree. -/
namespace FO2PO.Decoding.GuardedWord.ArityValidation

open Statements

def completeStep (token : Token n) (trees : Nat) : Option Nat :=
  if token.arity ≤ trees then some (trees - token.arity + 1) else none

def complete : List (Token n) → Nat → Option Nat
  | [], trees => some trees
  | token :: rest, trees => (completeStep token trees).bind (complete rest)

private def pendingAfter : List (Token n) → Nat → Option Nat
  | [], pending => some pending
  | _ :: _, 0 => none
  | token :: rest, pending + 1 => pendingAfter rest (pending + token.arity)

theorem complete_append (xs ys : List (Token n)) (trees : Nat) :
    complete (xs ++ ys) trees = (complete xs trees).bind (complete ys) := by
  induction xs generalizing trees with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, complete]
    cases completeStep x trees <;> simp [ih]

private theorem step_inverse (token : Token n) (trees pending : Nat) :
    completeStep token trees = some pending ↔ ∃ k, pending = k + 1 ∧ trees = k + token.arity := by
  unfold completeStep
  by_cases enough : token.arity ≤ trees
  · simp only [enough, ite_true, Option.some.injEq]
    constructor
    · intro h
      exact ⟨trees - token.arity, by omega, by omega⟩
    · rintro ⟨k, h, eq⟩
      omega
  · simp only [enough, ite_false, reduceCtorEq, false_iff]
    rintro ⟨k, _, eq⟩
    omega

private theorem complete_reverse (tokens : List (Token n)) (trees pending : Nat) :
    complete tokens.reverse trees = some pending ↔ pendingAfter tokens pending = some trees := by
  induction tokens generalizing trees pending with
  | nil => simp [complete, pendingAfter, eq_comm]
  | cons token rest ih =>
    rw [List.reverse_cons, complete_append]
    change (complete rest.reverse trees).bind (complete [token]) = some pending ↔ _
    cases result : complete rest.reverse trees with
    | none =>
      simp only [Option.bind_none, reduceCtorEq, false_iff]
      cases pending with
      | zero => simp [pendingAfter]
      | succ k =>
        intro ran
        have some := (ih trees (k + token.arity)).mpr ran
        rw [result] at some
        contradiction
    | some v =>
      have singleton : complete [token] v = completeStep token v := by
        unfold complete
        cases completeStep token v <;> rfl
      simp only [Option.bind_some, singleton, step_inverse]
      cases pending with
      | zero => simp [pendingAfter]
      | succ k =>
        constructor
        · rintro ⟨j, eq, h⟩
          have same : j = k := by omega
          subst j
          exact (ih trees (k + token.arity)).mp (result.trans (congrArg some h))
        · intro h
          have actual := (ih trees (k + token.arity)).mpr h
          rw [result, Option.some.injEq] at actual
          exact ⟨k, rfl, actual⟩

theorem tokenCount_le (tokens : List (Token n)) : tokens.length ≤ (tokens.flatMap Token.source).length := by
  induction tokens with
  | nil => simp
  | cons token rest ih =>
    have pos := token.source_nonempty
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

private theorem scan_pendingAfter (tokens : List (Token n)) (fuel pending : Nat) (budget : tokens.length ≤ fuel) :
    scan n fuel pending (tokens.flatMap Token.source) =
      if pendingAfter tokens pending = some 0 then some (tokens.flatMap Token.target) else none := by
  induction tokens generalizing fuel pending with
  | nil =>
    have absent : readToken n [] = none := by
      cases h : readToken n [] with
      | none => rfl
      | some result =>
        obtain ⟨token, rest⟩ := result
        have empty := readToken_eq_some_iff.mp h
        have positive := token.source_nonempty
        simp at empty
        simp [empty.1] at positive
    cases fuel <;> cases pending <;> simp [scan, pendingAfter, absent]
  | cons token rest ih =>
    cases fuel with
    | zero => simp at budget
    | succ fuel =>
      have restBound : rest.length ≤ fuel := by simpa using budget
      cases pending with
      | zero =>
        cases shape : token.source with
        | nil => have nonempty := token.source_nonempty; simp [shape] at nonempty
        | cons b tail => simp [scan, pendingAfter, List.flatMap_cons, shape]
      | succ pending =>
        simp only [List.flatMap_cons, scan, readToken_source, Option.bind_eq_bind, Option.bind_some, pendingAfter,
          ih fuel (pending + token.arity) restBound]
        split <;> rfl

/-- The reverse count finishes at one exactly when the source bit string is
the body of one formula over these predicate indices. -/
theorem complete_iff_formula (tokens : List (Token n)) :
    complete tokens.reverse 0 = some 1 ↔ ∃ p : Guarded.Guarded n, encodeSyntax p = tokens.flatMap Token.source := by
  rw [complete_reverse]
  let input := tokens.flatMap Token.source
  have parsed := scan_pendingAfter tokens input.length 1 (tokenCount_le tokens)
  constructor
  · intro h
    simp only [h, ite_true] at parsed
    obtain ⟨p, shape, _⟩ := scan_iff_formula.mp parsed
    exact ⟨p, shape⟩
  · rintro ⟨p, shape⟩
    have ran : scan n input.length 1 input = some (encodeFormula (Guarded.translate p)) :=
      scan_iff_formula.mpr ⟨p, shape, rfl⟩
    by_cases valid : pendingAfter tokens 1 = some 0
    · exact valid
    · simp only [valid, ite_false] at parsed
      change scan n input.length 1 input = none at parsed
      rw [parsed] at ran
      contradiction

open Pending (Update)

private abbrev WorkCell := Cell 7
private abbrev R := @AlphabetTape.pointRight 7
private abbrev L := @AlphabetTape.pointLeft 7
private abbrev bit := AlphabetTape.binaryCell 5
private abbrev cells (w : Word) := w.map bit
private abbrev mark := Pending.ArityProbe.marker
private abbrev sentinel := Reserve.sentinel
private abbrev ticks (count : Nat) : List WorkCell := List.replicate count (bit true)
private abbrev blanks (count : Nat) : List WorkCell := List.replicate count 0
private def plain (a : WorkCell) : Bool := a == 0 || a == bit false || a == bit true

private def needs : Update → Nat
  | .remove => 0
  | .keep => 1
  | .add => 2

private theorem needs_token (token : Token n) : needs (Update.forToken token) = token.arity := by
  cases token with
  | atom index v => rfl
  | operator op => cases op <;> rfl

private abbrev shuttle : AlphabetMachine 7 where
  states := 14
  start := 0
  transition q a := match q.val with
    | 0 => match Pending.ArityProbe.readMarker a with
      | some .remove => .step 1 a .right
      | some .keep => .step 2 a .right
      | some .add => .step 3 a .right
      | none => .halt false
    | 1 => if plain a then .step 1 a .right else if a = sentinel then .step 4 a .right else .halt false
    | 2 => if plain a then .step 2 a .right else if a = sentinel then .step 5 a .right else .halt false
    | 3 => if plain a then .step 3 a .right else if a = sentinel then .step 7 a .right else .halt false
    | 4 => if a = bit true then .step 4 a .right else if a = 0 then .step 9 (bit true) .left else .halt false
    | 5 => if a = bit true then .step 9 a .left else .halt false
    | 7 => if a = bit true then .step 8 a .right else .halt false
    | 8 => if a = bit true then .step 10 a .right else .halt false
    | 9 => if a = bit true then .step 9 a .left else if a = sentinel then .step 12 a .left else .halt false
    | 10 => if a = bit true then .step 10 a .right else if a = 0 then .step 11 0 .left else .halt false
    | 11 => if a = bit true then .step 9 0 .left else .halt false
    | 12 => if plain a then .step 12 a .left
            else if (Pending.ArityProbe.readMarker a).isSome then .step 13 (bit true) .stay else .halt false
    | 13 => .halt true
    | _ => .halt false

private def outward : Update → Fin 14
  | .remove => 1
  | .keep => 2
  | .add => 3

private def atCounter : Update → Fin 14
  | .remove => 4
  | .keep => 5
  | .add => 7

private theorem takeCounter (update : Update) (path left counter : List WorkCell)
    (valid : ∀ a ∈ path, plain a = true) :
    shuttle.Steps (path.length + 2) 0 (R left (mark update :: (path ++ sentinel :: counter)))
      (atCounter update) (R (sentinel :: (path.reverse ++ mark update :: left)) counter) := by
  have start : shuttle.Steps 1 0 (R left (mark update :: (path ++ sentinel :: counter))) (outward update)
      (R (mark update :: left) (path ++ sentinel :: counter)) := by
    apply AlphabetMachine.Steps.one (a := mark update) (d := .right)
    cases update <;> rfl
  have across := shuttle.sweepRight (outward update) id path (mark update :: left) (sentinel :: counter) (by
    intro a ha
    have yes := valid a ha
    cases update
    · change (if plain a then AlphabetAction.step (1 : Fin 14) a .right else _) = _
      simp [outward, yes]
    · change (if plain a then AlphabetAction.step (2 : Fin 14) a .right else _) = _
      simp [outward, yes]
    · change (if plain a then AlphabetAction.step (3 : Fin 14) a .right else _) = _
      simp [outward, yes])
  simp only [List.map_id] at across
  have cross : shuttle.Steps 1 (outward update) (R (path.reverse ++ mark update :: left) (sentinel :: counter))
      (atCounter update) (R (sentinel :: (path.reverse ++ mark update :: left)) counter) := by
    apply AlphabetMachine.Steps.one (a := sentinel) (d := .right)
    cases update <;> rfl
  have trace := start.trans (across.trans cross)
  have steps : 1 + (path.length + 1) = path.length + 2 := by omega
  rwa [steps] at trace

private theorem returnToken (update : Update) (path left counter : List WorkCell)
    (valid : ∀ a ∈ path, plain a = true) :
    shuttle.Steps (path.length + 1) 12 (L (path.reverse ++ mark update :: left) (sentinel :: counter))
      13 (R left (bit true :: (path ++ sentinel :: counter))) := by
  have across := shuttle.sweepLeft 12 id path.reverse (mark update :: left) (sentinel :: counter) (by
    intro a ha
    have yes := valid a (List.mem_reverse.mp ha)
    change (if plain a then AlphabetAction.step (12 : Fin 14) a .left else _) = _
    simp [yes])
  simp only [List.length_reverse, List.reverse_reverse, List.map_id] at across
  have restore : shuttle.Steps 1 12 (L (mark update :: left) (path ++ sentinel :: counter))
      13 (R left (bit true :: (path ++ sentinel :: counter))) := by
    apply AlphabetMachine.Steps.one (a := bit true) (d := .stay)
    cases update <;> rfl
  exact across.trans restore

private theorem scanTicks (s : Fin 14) (count : Nat) (left right : List WorkCell)
    (edge : shuttle.transition s (bit true) = .step s (bit true) .right) :
    shuttle.Steps count s (R left (ticks count ++ right)) s (R (ticks count ++ left) right) := by
  simpa only [List.length_replicate, List.reverse_replicate, List.map_id] using
    (shuttle.sweepRight s id (ticks count) left right (fun a h => List.eq_of_mem_replicate h ▸ edge))

private theorem leaveCounter (count : Nat) (left right : List WorkCell) :
    shuttle.Steps (count + 1) 9 (L (ticks count ++ sentinel :: left) right)
      12 (L left (sentinel :: (ticks count ++ right))) := by
  have back := shuttle.sweepLeft 9 id (ticks count) (sentinel :: left) right (by
    intro a ha
    obtain rfl := List.eq_of_mem_replicate ha
    rfl)
  simp only [List.length_replicate, List.reverse_replicate, List.map_id] at back
  have cross : shuttle.Steps 1 9 (L (sentinel :: left) (ticks count ++ right))
      12 (L left (sentinel :: (ticks count ++ right))) := .one (a := sentinel) (d := .left) rfl
  exact back.trans cross

private theorem addTree (count pad : Nat) (left : List WorkCell) :
    shuttle.Steps (2 * count + 2) 4 (R (sentinel :: left) (ticks count ++ blanks pad))
      12 (L left (sentinel :: (ticks (count + 1) ++ blanks (pad - 1)))) := by
  have seek := scanTicks 4 count (sentinel :: left) (blanks pad) rfl
  have put : shuttle.Steps 1 4 (R (ticks count ++ sentinel :: left) (blanks pad))
      9 (L (ticks count ++ sentinel :: left) (bit true :: blanks (pad - 1))) := by
    cases pad <;> exact .one (a := bit true) (d := .left) rfl
  have back := leaveCounter count left (bit true :: blanks (pad - 1))
  have shape : ticks count ++ bit true :: blanks (pad - 1) = ticks (count + 1) ++ blanks (pad - 1) := by
    simp only [ticks]
    rw [List.replicate_succ', List.append_assoc]
    rfl
  rw [shape] at back
  have trace := seek.trans (put.trans back)
  have steps : count + (1 + (count + 1)) = 2 * count + 2 := by omega
  rwa [steps] at trace

private theorem keepTree (count pad : Nat) (left : List WorkCell) :
    shuttle.Steps 2 5 (R (sentinel :: left) (ticks (count + 1) ++ blanks pad))
      12 (L left (sentinel :: (ticks (count + 1) ++ blanks pad))) := by
  have read : shuttle.Steps 1 5 (R (sentinel :: left) (ticks (count + 1) ++ blanks pad))
      9 (L (sentinel :: left) (ticks (count + 1) ++ blanks pad)) := .one (a := bit true) (d := .left) rfl
  exact read.trans (leaveCounter 0 left (ticks (count + 1) ++ blanks pad))

private theorem mergeTrees (count pad : Nat) (left : List WorkCell) :
    shuttle.Steps (2 * count + 6) 7 (R (sentinel :: left) (ticks (count + 2) ++ blanks pad))
      12 (L left (sentinel :: (ticks (count + 1) ++ blanks (pad - 1 + 2)))) := by
  have first : shuttle.Steps 1 7 (R (sentinel :: left) (ticks (count + 2) ++ blanks pad))
      8 (R (bit true :: sentinel :: left) (ticks (count + 1) ++ blanks pad)) := .one (a := bit true) (d := .right) rfl
  have second : shuttle.Steps 1 8 (R (bit true :: sentinel :: left) (ticks (count + 1) ++ blanks pad))
      10 (R (bit true :: bit true :: sentinel :: left) (ticks count ++ blanks pad)) := .one (a := bit true) (d := .right) rfl
  have seek := scanTicks 10 count (bit true :: bit true :: sentinel :: left) (blanks pad) rfl
  have shape : ticks count ++ bit true :: bit true :: sentinel :: left = ticks (count + 2) ++ sentinel :: left := by
    simp only [ticks]
    rw [List.replicate_succ' (n := count + 1), List.replicate_succ' (n := count)]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [shape] at seek
  have last : shuttle.Steps 1 10 (R (ticks (count + 2) ++ sentinel :: left) (blanks pad))
      11 (L (ticks (count + 2) ++ sentinel :: left) (0 :: blanks (pad - 1))) := by
    cases pad <;> exact .one (a := 0) (d := .left) rfl
  have erase : shuttle.Steps 1 11 (L (ticks (count + 2) ++ sentinel :: left) (0 :: blanks (pad - 1)))
      9 (L (ticks (count + 1) ++ sentinel :: left) (blanks (pad - 1 + 2))) := .one (a := 0) (d := .left) rfl
  have trace := first.trans (second.trans (seek.trans (last.trans (erase.trans (leaveCounter (count + 1) left _)))))
  have cost : 1 + (1 + (count + (1 + (1 + (count + 1 + 1))))) = 2 * count + 6 := by omega
  rwa [cost] at trace

private theorem updateCounter (update : Update) (count pad : Nat) (left : List WorkCell) (enough : needs update ≤ count) :
    ∃ steps spare, steps ≤ 2 * count + 3 ∧
      shuttle.Steps steps (atCounter update) (R (sentinel :: left) (ticks count ++ blanks pad)) 12
        (L left (sentinel :: (ticks (count - needs update + 1) ++ blanks spare))) := by
  cases update with
  | remove => exact ⟨_, _, by omega, addTree count pad left⟩
  | keep =>
    change 1 ≤ count at enough
    obtain ⟨more, shape⟩ := Nat.exists_eq_add_of_le enough
    have form : count = more + 1 := by omega
    rw [form]
    exact ⟨2, pad, by omega, keepTree more pad left⟩
  | add =>
    change 2 ≤ count at enough
    obtain ⟨more, shape⟩ := Nat.exists_eq_add_of_le enough
    have form : count = more + 2 := by omega
    rw [form]
    exact ⟨2 * more + 6, pad - 1 + 2, by omega, mergeTrees more pad left⟩

private theorem rejectCounter (update : Update) (count pad : Nat) (left : List WorkCell) (missing : count < needs update) :
    ∃ steps stop out, steps ≤ 1 ∧ out.head = 0 ∧ shuttle.transition stop out.head = .halt false ∧
      shuttle.Steps steps (atCounter update) (R (sentinel :: left) (ticks count ++ blanks pad)) stop out := by
  have blank (left : List WorkCell) : (R left (blanks pad)).head = 0 := by cases pad <;> rfl
  cases update with
  | remove => simp [needs] at missing
  | keep =>
    have empty : count = 0 := by change count < 1 at missing; omega
    subst count
    refine ⟨0, 5, R (sentinel :: left) (blanks pad), by omega, blank _, ?_, .refl _ _⟩
    rw [blank]
    rfl
  | add =>
    have possible : count = 0 ∨ count = 1 := by change count < 2 at missing; omega
    rcases possible with rfl | rfl
    · refine ⟨0, 7, R (sentinel :: left) (blanks pad), by omega, blank _, ?_, .refl _ _⟩
      rw [blank]
      rfl
    · refine ⟨1, 8, R (bit true :: sentinel :: left) (blanks pad), by omega, blank _, ?_, ?_⟩
      · rw [blank]
        rfl
      · exact .one (a := bit true) (d := .right) rfl

private def shuttleFuel (distance count : Nat) : Nat := 2 * distance + 2 * count + 8

private theorem shuttle_accept (update : Update) (distance count pad : Nat) (path left : List WorkCell)
    (valid : ∀ a ∈ path, plain a = true) (size : path.length ≤ distance) (enough : needs update ≤ count) :
    ∃ spare, shuttle.runFrom (shuttleFuel distance count) shuttle.start
        (R left (mark update :: (path ++ sentinel :: (ticks count ++ blanks pad)))) =
      some (true, R left (bit true :: (path ++ sentinel :: (ticks (count - needs update + 1) ++ blanks spare)))) := by
  have across := takeCounter update path left (ticks count ++ blanks pad) valid
  obtain ⟨steps, spare, bound, changed⟩ := updateCounter update count pad (path.reverse ++ mark update :: left) enough
  have back := returnToken update path left (ticks (count - needs update + 1) ++ blanks spare) valid
  have trace := across.trans (changed.trans back)
  exact ⟨spare, trace.runFrom rfl (by unfold shuttleFuel; omega)⟩

private theorem shuttle_reject (update : Update) (distance count pad : Nat) (path left : List WorkCell)
    (valid : ∀ a ∈ path, plain a = true) (size : path.length ≤ distance) (missing : count < needs update) :
    ∃ out, out.head = 0 ∧ shuttle.runFrom (shuttleFuel distance count) shuttle.start
      (R left (mark update :: (path ++ sentinel :: (ticks count ++ blanks pad)))) = some (false, out) := by
  have across := takeCounter update path left (ticks count ++ blanks pad) valid
  obtain ⟨steps, stop, out, bound, blank, halted, rejected⟩ := rejectCounter update count pad
    (path.reverse ++ mark update :: left) missing
  exact ⟨out, blank, (across.trans rejected).runFrom halted (by unfold shuttleFuel; omega)⟩

private theorem source_first (token : Token n) : cells token.source = bit true :: cells token.source.tail := by
  cases token with
  | atom index v => rfl
  | operator op => cases op <;> rfl

private theorem plainWord (word : Word) (space : Nat) : ∀ a ∈ cells word ++ blanks space, plain a = true := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
    cases b <;> rfl
  · obtain rfl := List.eq_of_mem_replicate h
    rfl

private def countToken := Pending.ArityProbe.machine.link shuttle fun b => if b then some shuttle.start else none

private def tokenFuel (span count : Nat) : Nat := 12 + shuttleFuel span count

private theorem preparedToken (token : Token n) (suffix : Word) (space count pad : Nat)
    (wall : WorkCell) (left : List WorkCell) (boundary : isBoundary wall = true) :
    Pending.ArityProbe.machine.runFrom 12 Pending.ArityProbe.machine.start
        (R (wall :: left) (cells (token.source ++ suffix) ++ (blanks space ++ sentinel :: (ticks count ++ blanks pad)))) =
      some (true, R (wall :: left) (mark (Update.forToken token) ::
        ((cells (token.source.tail ++ suffix) ++ blanks space) ++ sentinel :: (ticks count ++ blanks pad)))) := by
  have ran := Pending.ArityProbe.run token wall left (cells suffix ++ (blanks space ++ sentinel :: (ticks count ++ blanks pad))) boundary
  simp only [cells, List.map_append, List.append_assoc] at ran ⊢
  exact ran

private theorem countToken_run (token : Token n) (suffix : Word) (space count pad span : Nat)
    (wall : WorkCell) (left : List WorkCell) (boundary : isBoundary wall = true)
    (width : token.source.length + suffix.length + space ≤ span) :
    ∃ out, countToken.runFrom (tokenFuel span count) countToken.start
        (R (wall :: left) (cells (token.source ++ suffix) ++ (blanks space ++ sentinel :: (ticks count ++ blanks pad)))) =
          some ((completeStep token count).isSome, out) ∧
      match completeStep token count with
      | none => out.head = 0
      | some c => ∃ spare, out = R (wall :: left)
          (cells (token.source ++ suffix) ++ (blanks space ++ sentinel :: (ticks c ++ blanks spare))) := by
  let path := cells (token.source.tail ++ suffix) ++ blanks space
  have length : path.length ≤ span := by
    have tailLength : token.source.tail.length ≤ token.source.length := by cases token.source <;> simp
    simp only [path, List.length_append, List.length_map, List.length_replicate]
    omega
  have prepared := preparedToken token suffix space count pad wall left boundary
  by_cases enough : token.arity ≤ count
  · obtain ⟨spare, ran⟩ := shuttle_accept (Update.forToken token) span count pad path (wall :: left)
      (plainWord (token.source.tail ++ suffix) space) length (by rwa [needs_token])
    have joined := Pending.ArityProbe.machine.link_continue shuttle (fun b => if b then some shuttle.start else none)
      prepared rfl ran
    rw [needs_token] at joined
    have rebuilt : bit true :: (path ++ sentinel :: (ticks (count - token.arity + 1) ++ blanks spare)) =
        cells (token.source ++ suffix) ++ (blanks space ++ sentinel :: (ticks (count - token.arity + 1) ++ blanks spare)) := by
      simp only [cells, List.map_append, List.append_assoc, path]
      have first := source_first token
      change token.source.map bit = bit true :: token.source.tail.map bit at first
      rw [first, List.cons_append]
    rw [rebuilt] at joined
    simp only [completeStep, enough, ite_true, Option.isSome_some]
    exact ⟨_, joined, spare, rfl⟩
  · obtain ⟨out, blank, ran⟩ := shuttle_reject (Update.forToken token) span count pad path (wall :: left)
      (plainWord (token.source.tail ++ suffix) space) length (by rw [needs_token]; omega)
    have joined := Pending.ArityProbe.machine.link_continue shuttle (fun b => if b then some shuttle.start else none)
      prepared rfl ran
    simp only [completeStep, enough, ite_false, Option.isSome_none]
    exact ⟨out, joined, blank⟩

private def checkNext := rewindMarkedToken.link countToken fun b => if b then some countToken.start else none

private def collect := checkNext.repeatWhen fun b _ => b

private def roundFuel (span capacity : Nat) : Nat := span + 3 + tokenFuel span capacity

private theorem complete_size (tokens : List (Token n)) (count result : Nat) (h : complete tokens count = some result) :
    result ≤ count + tokens.length := by
  induction tokens generalizing count with
  | nil =>
    have equal : count = result := Option.some.inj h
    omega
  | cons token rest ih =>
    by_cases enough : token.arity ≤ count
    · simp only [complete, completeStep, enough, ite_true, Option.bind_some] at h
      have bound := ih _ h
      simp only [List.length_cons]
      omega
    · simp [complete, completeStep, enough] at h

private theorem collect_run (tokens : List (Token n)) (suffix : Word) (space count pad span capacity : Nat)
    (header : List WorkCell) (width : (tokens.flatMap Token.source).length + suffix.length + space ≤ span)
    (countBound : count + tokens.length ≤ capacity) :
    ∃ out, collect.runFrom ((tokens.length + 1) * roundFuel span capacity) collect.start
        (R (tokens.flatMap Token.crossed ++ bodyStart :: header)
          (cells suffix ++ (blanks space ++ sentinel :: (ticks count ++ blanks pad)))) = some (false, out) ∧
      match complete tokens count with
      | none => out.head = 0
      | some trees => ∃ spare, out = R header (bodyStart ::
          (cells (tokens.reverse.flatMap Token.source ++ suffix) ++ (blanks space ++ sentinel :: (ticks trees ++ blanks spare)))) := by
  induction tokens generalizing suffix count pad with
  | nil =>
    let data := cells suffix ++ (blanks space ++ sentinel :: (ticks count ++ blanks pad))
    have halt : rewindMarkedToken.runFrom 2 rewindMarkedToken.start (R (bodyStart :: header) data) =
        some (false, R header (bodyStart :: data)) := by
      cases eq : data with
      | nil => have h := congrArg List.length eq; simp [data] at h
      | cons first right => rfl
    have atHeader := rewindMarkedToken.link_stop countToken (fun b => if b then some countToken.start else none) halt rfl
    have stopped := checkNext.repeat_stop (fun b _ => b) atHeader rfl
    have enough : 2 ≤ roundFuel span capacity := by unfold roundFuel; omega
    obtain ⟨extra, fuelEq⟩ := Nat.exists_eq_add_of_le enough
    simp only [List.length_nil, Nat.zero_add, Nat.one_mul, List.flatMap_nil, List.nil_append, complete, List.reverse_nil]
    rw [fuelEq]
    exact ⟨_, collect.runFrom_add stopped extra, pad, rfl⟩
  | cons token rest ih =>
    let data := cells suffix ++ (blanks space ++ sentinel :: (ticks count ++ blanks pad))
    obtain ⟨wall, left, form, boundary⟩ := markedToken_preceding_boundary rest header
    have rewind : rewindMarkedToken.runFrom (token.source.length + 3) rewindMarkedToken.start
        (R (token.crossed ++ wall :: left) data) = some (true, R (wall :: left) (cells token.source ++ data)) := by
      cases shape : data with
      | nil => have h := congrArg List.length shape; simp [data] at h
      | cons first right => exact rewindMarkedToken_run token wall first left right boundary
    simp only [List.flatMap_cons, List.length_append] at width
    have tokenWidth : token.source.length + suffix.length + space ≤ span := by omega
    obtain ⟨mid, ran, state⟩ := countToken_run token suffix space count pad span wall left boundary tokenWidth
    have actualInput : cells (token.source ++ suffix) ++ (blanks space ++ sentinel :: (ticks count ++ blanks pad)) =
        cells token.source ++ data := by simp only [cells, data, List.map_append, List.append_assoc]
    rw [actualInput] at ran
    have first := rewindMarkedToken.link_continue countToken (fun b => if b then some countToken.start else none) rewind rfl ran
    rw [← form] at first
    have enough : token.source.length + 3 + tokenFuel span count ≤ roundFuel span capacity := by
      unfold tokenFuel shuttleFuel roundFuel
      simp only [tokenFuel, shuttleFuel]
      simp only [List.length_cons] at countBound
      omega
    obtain ⟨extra, budget⟩ := Nat.exists_eq_add_of_le enough
    have widened := checkNext.runFrom_add first extra
    rw [← budget] at widened
    have time : (rest.length + 1 + 1) * roundFuel span capacity =
        roundFuel span capacity + (rest.length + 1) * roundFuel span capacity := by
      rw [Nat.succ_mul]
      exact Nat.add_comm _ _
    simp only [List.length_cons, time]
    cases read : completeStep token count with
    | none =>
      rw [read] at widened state
      have stopped := checkNext.repeat_stop (fun b _ => b) widened rfl
      simp only [List.flatMap_cons, List.append_assoc, complete, read, Option.bind_none]
      exact ⟨mid, collect.runFrom_add stopped _, state⟩
    | some trees =>
      rw [read] at widened state
      obtain ⟨spare, rfl⟩ := state
      have nextWidth : (rest.flatMap Token.source).length + (token.source ++ suffix).length + space ≤ span := by
        simp only [List.length_append]
        omega
      obtain ⟨remaining, eq, _⟩ := (step_inverse token count trees).mp read
      have nextCount : trees + rest.length ≤ capacity := by
        simp only [List.length_cons] at countBound
        omega
      obtain ⟨out, more, result⟩ := ih (token.source ++ suffix) trees spare nextWidth nextCount
      rw [form] at more
      have continued := checkNext.repeat_continue (fun b _ => b) widened rfl more
      change collect.runFrom _ collect.start _ = _ at continued
      refine ⟨out, ?_, ?_⟩
      · simp only [List.flatMap_cons, List.append_assoc]
        exact continued
      · simp only [complete, read, Option.bind_some, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
          List.append_assoc]
        exact result

private abbrev finish : AlphabetMachine 7 where
  states := 10
  start := 0
  transition q a := match q.val with
    | 0 => if a = bodyStart then .step 1 a .right else .halt false
    | 1 => if plain a then .step 1 a .right else if a = sentinel then .step 2 a .right else .halt false
    | 2 => if a = bit true then .step 3 a .right else .halt false
    | 3 => if a = 0 then .step 5 0 .left else if a = bit true then .step 4 a .right else .halt false
    | 4 => if a = bit true then .step 4 a .right else .halt false
    | 5 => if a = bit true then .step 6 0 .left else .halt false
    | 6 => if a = sentinel then .step 7 0 .left else .halt false
    | 7 => if plain a then .step 7 a .left else if a = bodyStart then .step 8 (bit false) .left else .halt false
    | 8 => if a = bit true then .step 8 a .left else if a = 0 then .step 9 0 .right else .halt false
    | _ => .halt true

private theorem finishSeek (count : Nat) (path counter : List WorkCell) (valid : ∀ a ∈ path, plain a = true) :
    finish.Steps (path.length + 2) 0 (R (ticks count) (bodyStart :: (path ++ sentinel :: counter)))
      2 (R (sentinel :: (path.reverse ++ bodyStart :: ticks count)) counter) := by
  have start : finish.Steps 1 0 (R (ticks count) (bodyStart :: (path ++ sentinel :: counter)))
      1 (R (bodyStart :: ticks count) (path ++ sentinel :: counter)) := .one (a := bodyStart) (d := .right) rfl
  have seek := finish.sweepRight 1 id path (bodyStart :: ticks count) (sentinel :: counter) (by
    intro a h
    have yes := valid a h
    change (if plain a then AlphabetAction.step (1 : Fin 10) a .right else _) = _
    simp [yes])
  simp only [List.map_id] at seek
  have read : finish.Steps 1 1 (R (path.reverse ++ bodyStart :: ticks count) (sentinel :: counter))
      2 (R (sentinel :: (path.reverse ++ bodyStart :: ticks count)) counter) := .one (a := sentinel) (d := .right) rfl
  have trace := start.trans (seek.trans read)
  have time : 1 + (path.length + 1) = path.length + 2 := by omega
  rwa [time] at trace

private theorem finishRewind (count : Nat) (path right : List WorkCell) (valid : ∀ a ∈ path, plain a = true) :
    finish.Steps (path.length + count + 2) 7 (L (path.reverse ++ bodyStart :: ticks count) right)
      9 (R [0] (ticks count ++ bit false :: (path ++ right))) := by
  have rewind := finish.sweepLeft 7 id path.reverse (bodyStart :: ticks count) right (by
    intro a h
    have yes := valid a (List.mem_reverse.mp h)
    change (if plain a then AlphabetAction.step (7 : Fin 10) a .left else _) = _
    simp [yes])
  simp only [List.length_reverse, List.reverse_reverse, List.map_id] at rewind
  have restore : finish.Steps 1 7 (L (bodyStart :: ticks count) (path ++ right))
      8 (L (ticks count) (bit false :: (path ++ right))) := .one (a := bit false) (d := .left) rfl
  have cross := finish.sweepLeft 8 id (ticks count) [] (bit false :: (path ++ right)) (by
    intro a h
    obtain rfl := List.eq_of_mem_replicate h
    rfl)
  simp only [List.length_replicate, List.append_nil, List.reverse_replicate, List.map_id] at cross
  have first : finish.Steps 1 8 (L [] (ticks count ++ bit false :: (path ++ right)))
      9 (R [0] (ticks count ++ bit false :: (path ++ right))) := .one (a := 0) (d := .right) rfl
  have trace := rewind.trans (restore.trans (cross.trans first))
  have time : path.length + (1 + (count + 1)) = path.length + count + 2 := by omega
  rwa [time] at trace

private def finishFuel (count span capacity : Nat) : Nat := 2 * span + count + capacity + 10

private theorem finish_accept (count pad span capacity : Nat) (path : List WorkCell)
    (plainPath : ∀ a ∈ path, plain a = true) (width : path.length ≤ span) :
    finish.runFrom (finishFuel count span capacity) finish.start
      (R (ticks count) (bodyStart :: (path ++ sentinel :: (ticks 1 ++ blanks pad)))) =
      some (true, R [0] (ticks count ++ bit false :: (path ++ blanks (pad - 1 + 3)))) := by
  let left := path.reverse ++ bodyStart :: ticks count
  have seek := finishSeek count path (ticks 1 ++ blanks pad) plainPath
  have first : finish.Steps 1 2 (R (sentinel :: left) (ticks 1 ++ blanks pad))
      3 (R (bit true :: sentinel :: left) (blanks pad)) := .one (a := bit true) (d := .right) rfl
  have exactOne : finish.Steps 1 3 (R (bit true :: sentinel :: left) (blanks pad))
      5 (L (bit true :: sentinel :: left) (0 :: blanks (pad - 1))) := by
    cases pad <;> exact .one (a := 0) (d := .left) rfl
  have clearTick : finish.Steps 1 5 (L (bit true :: sentinel :: left) (0 :: blanks (pad - 1)))
      6 (L (sentinel :: left) (0 :: 0 :: blanks (pad - 1))) := .one (a := 0) (d := .left) rfl
  have clearEnd : finish.Steps 1 6 (L (sentinel :: left) (0 :: 0 :: blanks (pad - 1)))
      7 (L left (blanks (pad - 1 + 3))) := .one (a := 0) (d := .left) rfl
  have back := finishRewind count path (blanks (pad - 1 + 3)) plainPath
  have trace := seek.trans (first.trans (exactOne.trans (clearTick.trans (clearEnd.trans back))))
  exact trace.runFrom rfl (by unfold finishFuel; omega)

private theorem finish_reject (count trees pad span capacity : Nat) (path : List WorkCell)
    (plainPath : ∀ a ∈ path, plain a = true) (width : path.length ≤ span) (room : trees ≤ capacity) (invalid : trees ≠ 1) :
    ∃ out, out.head = 0 ∧ finish.runFrom (finishFuel count span capacity) finish.start
      (R (ticks count) (bodyStart :: (path ++ sentinel :: (ticks trees ++ blanks pad)))) = some (false, out) := by
  have blank (left : List WorkCell) : (R left (blanks pad)).head = 0 := by cases pad <;> rfl
  let left := path.reverse ++ bodyStart :: ticks count
  have seek := finishSeek count path (ticks trees ++ blanks pad) plainPath
  cases trees with
  | zero =>
    refine ⟨R (sentinel :: left) (blanks pad), blank _, seek.runFrom ?_ (by unfold finishFuel; omega)⟩
    change finish.transition 2 (R (sentinel :: left) (blanks pad)).head = _
    rw [blank]
    rfl
  | succ trees =>
    cases trees with
    | zero => exact (invalid rfl).elim
    | succ rest =>
      have first : finish.Steps 1 2 (R (sentinel :: left) (ticks (rest + 2) ++ blanks pad))
          3 (R (bit true :: sentinel :: left) (ticks (rest + 1) ++ blanks pad)) := .one (a := bit true) (d := .right) rfl
      have second : finish.Steps 1 3 (R (bit true :: sentinel :: left) (ticks (rest + 1) ++ blanks pad))
          4 (R (bit true :: bit true :: sentinel :: left) (ticks rest ++ blanks pad)) := .one (a := bit true) (d := .right) rfl
      have last := finish.sweepRight 4 id (ticks rest) (bit true :: bit true :: sentinel :: left) (blanks pad) (by
        intro a ha
        obtain rfl := List.eq_of_mem_replicate ha
        rfl)
      simp only [List.length_replicate, List.reverse_replicate, List.map_id] at last
      let out := R (ticks rest ++ bit true :: bit true :: sentinel :: left) (blanks pad)
      have trace := seek.trans (first.trans (second.trans last))
      have stop : finish.transition 4 out.head = .halt false := by
        change finish.transition 4 (R (ticks rest ++ bit true :: bit true :: sentinel :: left) (blanks pad)).head = _
        rw [blank]
        rfl
      exact ⟨out, blank _, trace.runFrom stop (by unfold finishFuel; omega)⟩

def marked : AlphabetMachine 7 := collect.link finish fun b => if b then none else some finish.start

def markedFuel (count size space : Nat) : Nat :=
  (size + 1) * roundFuel (size + space) size + finishFuel count (size + space) size

private theorem reverse_source_length (tokens : List (Token n)) :
    (tokens.reverse.flatMap Token.source).length = (tokens.flatMap Token.source).length := by
  induction tokens with
  | nil => rfl
  | cons token rest ih =>
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.length_append, ih]
    exact Nat.add_comm _ _

private theorem padLayout (count : Nat) (body : Word) (pad : Nat) :
    R [0] (ticks count ++ bit false :: (cells body ++ blanks pad)) =
      (AlphabetTape.binaryInput 5 (List.replicate count true ++ false :: body)).pad 1 pad := by
  rw [AlphabetTape.binaryInput_pointRight]
  simp only [List.map_append, List.map_replicate, List.map_cons]
  cases count with
  | zero => rfl
  | succ rest =>
    simp only [ticks, List.replicate_succ, List.cons_append]
    simp [R, AlphabetTape.pointRight, AlphabetTape.pad, AlphabetTape.readSide]

/-- Check a marked stream with in-range predicate indices. Accept exactly a
single formula. Restore its input on success and stop on a blank on failure. -/
theorem marked_run (tokens : List (Token n)) (space : Nat) :
    let body := tokens.flatMap Token.source
    let input := List.replicate n true ++ false :: body
    ∃ accepted out, marked.runFrom (markedFuel n body.length space) marked.start
        (R (tokens.reverse.flatMap Token.crossed ++ bodyStart :: ticks n) (blanks space ++ [sentinel])) =
          some (accepted, out) ∧
      (accepted = true ↔ ∃ p : Guarded.Guarded n, encodeSyntax p = body) ∧
      (accepted = true → ∃ pad, out = (AlphabetTape.binaryInput 5 input).pad 1 pad) ∧
      (accepted = false → out.head = 0) := by
  dsimp only
  let body := tokens.flatMap Token.source
  let size := body.length
  let path := cells body ++ blanks space
  have width : (tokens.reverse.flatMap Token.source).length + ([] : Word).length + space ≤ size + space := by
    rw [reverse_source_length]
    simp [body, size]
  have countBound : 0 + tokens.reverse.length ≤ size := by simpa [size, body] using tokenCount_le tokens
  obtain ⟨mid, collected, result⟩ := collect_run tokens.reverse [] space 0 0 (size + space) size (ticks n) width countBound
  simp only [List.length_reverse, List.map_nil, List.nil_append, List.replicate_zero, List.append_nil] at collected
  have countLe := tokenCount_le tokens
  have enough := Nat.mul_le_mul_right (roundFuel (size + space) size) (Nat.add_le_add_right countLe 1)
  obtain ⟨extra, steps⟩ := Nat.exists_eq_add_of_le enough
  have wide := collect.runFrom_add collected extra
  change (size + 1) * roundFuel (size + space) size = (tokens.length + 1) * roundFuel (size + space) size + extra at steps
  rw [← steps] at wide
  have formula := complete_iff_formula tokens
  have pathLen : path.length ≤ size + space := by simp [path, size]
  cases answer : complete tokens.reverse 0 with
  | none =>
    rw [answer] at result
    have reject : finish.runFrom (finishFuel n (size + space) size) finish.start mid = some (false, mid) := by
      unfold finishFuel
      rw [show 2 * (size + space) + n + size + 10 = (2 * (size + space) + n + size + 9) + 1 by omega,
        AlphabetMachine.runFrom.eq_2, result]
      rfl
    have stopped := collect.link_continue finish (fun b => if b then none else some finish.start) wide rfl reject
    rw [answer] at formula
    exact ⟨false, mid, stopped, by simpa using formula, by simp, fun _ => result⟩
  | some trees =>
    rw [answer] at result formula
    obtain ⟨padding, rfl⟩ := result
    simp only [List.reverse_reverse, List.append_nil] at wide
    by_cases one : trees = 1
    · subst trees
      have restored := finish_accept n padding (size + space) size path (plainWord body space) pathLen
      simp only [path, List.append_assoc] at restored
      have joined := collect.link_continue finish (fun b => if b then none else some finish.start) wide rfl restored
      have layout : R [0] (ticks n ++ bit false :: (path ++ blanks (padding - 1 + 3))) =
          (AlphabetTape.binaryInput 5 (List.replicate n true ++ false :: body)).pad 1 (space + (padding - 1 + 3)) := by
        simp only [path, List.append_assoc, List.replicate_append_replicate]
        exact padLayout n body _
      simp only [path, List.append_assoc] at layout
      exact ⟨true, _, joined, by simpa using formula, fun _ => ⟨_, layout⟩, by simp⟩
    · have capped : trees ≤ size := by
        have bound := complete_size tokens.reverse 0 trees answer
        simpa using Nat.le_trans bound (by simpa [size, body] using countLe)
      obtain ⟨out, blank, rejected⟩ := finish_reject n trees padding (size + space) size path (plainWord body space) pathLen capped one
      simp only [path, List.append_assoc] at rejected
      have stopped := collect.link_continue finish (fun b => if b then none else some finish.start) wide rfl rejected
      exact ⟨false, out, stopped, by simpa [one] using formula, by simp, fun _ => blank⟩

private def markInput := Reserve.machine.link scanInputBoundaries fun b => if b then some scanInputBoundaries.start else none

private abbrev clearHead : AlphabetMachine 7 where
  states := 2
  start := 0
  transition q _ := if q.val = 0 then .step 1 0 .stay else .halt false

private def operandEntry (b : Bool) : Option (Fin marked.states) := if b then some marked.start else none

private def checkMarked := IndexValidation.markedMachine.link marked operandEntry

private def validateEntry (b : Bool) : Option (Fin checkMarked.states) := if b then some checkMarked.start else none

private def validateCore := markInput.link checkMarked validateEntry

private def onFailure (b : Bool) : Option (Fin clearHead.states) := if b then none else some clearHead.start

def validate : AlphabetMachine 7 := validateCore.link clearHead onFailure

def fuel (size : Nat) : Nat :=
  24 * (Reserve.extraPerBit + 2) * (size + 1) ^ 2 + (size + 2 + 4 * (size + 2) ^ 3) +
    IndexValidation.markedFuel size + markedFuel size size (Reserve.reserveSize Reserve.extraPerBit size) + 2

private theorem cleanup {steps : Nat} {start out : AlphabetTape 7} {ok : Bool}
    (ran : validateCore.runFrom steps validateCore.start start = some (ok, out)) :
    ∃ final, validate.runFrom (steps + 2) validate.start start = some (ok, final) ∧
      (ok = true → final = out) ∧ (ok = false → final.head = 0) := by
  cases ok with
  | false =>
    have clear : clearHead.runFrom 2 clearHead.start out = some (false, out.move 0 .stay) := rfl
    exact ⟨out.move 0 .stay, validateCore.link_continue clearHead onFailure ran rfl clear, by simp, fun _ => rfl⟩
  | true =>
    have stopped := validateCore.link_stop clearHead onFailure ran rfl
    exact ⟨out, validate.runFrom_add stopped 2, fun _ => rfl, by simp⟩

private theorem reserveFrame (size : Nat) :
    blanks (Reserve.reserveSize Reserve.extraPerBit size) ++ [sentinel] =
      0 :: (blanks ((Reserve.extraPerBit + 1) * size) ++ [sentinel]) := by
  simp [Reserve.reserveSize, List.replicate_succ]

private theorem scanFuel_le {count body size : Nat} (header : count ≤ size) (within : body ≤ size) :
    count + 2 + boundaryFuel body ≤ size + 2 + 4 * (size + 2) ^ 3 := by
  have lexBound := Nat.le_trans (boundaryFuel_cubic body)
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.add_le_add_right within 2) 3))
  omega

private theorem scanCanonical (tokens : List (Token n)) (count : Nat) :
    let body := tokens.flatMap Token.source
    let input := List.replicate count true ++ false :: body
    let size := input.length
    let frames := R (tokens.reverse.flatMap Token.crossed ++ bodyStart :: ticks count)
      (blanks (Reserve.reserveSize Reserve.extraPerBit size) ++ [sentinel])
    markInput.runFrom (Reserve.fuel Reserve.extraPerBit size + (count + 2 + boundaryFuel body.length)) markInput.start
      (AlphabetTape.binaryInput 5 input) = some (true, frames) := by
  dsimp only
  let body := tokens.flatMap Token.source
  let input := List.replicate count true ++ false :: body
  let size := input.length
  let right := blanks (Reserve.reserveSize Reserve.extraPerBit size) ++ [sentinel]
  have reserved := Reserve.machine_run input
  have layout : cells input ++ right = ticks count ++ bit false :: (cells body ++ right) := by
    simp [input, List.map_append, List.map_replicate, List.append_assoc]
  change Reserve.machine.runFrom _ Reserve.machine.start (AlphabetTape.binaryInput 5 input) = some (true, R [] (cells input ++ right)) at reserved
  rw [layout] at reserved
  have headBlank : (R [] right).head = 0 := rfl
  exact Reserve.machine.link_continue scanInputBoundaries (fun b => if b then some scanInputBoundaries.start else none)
    reserved rfl (scanInputBoundaries_framed_run count tokens right headBlank)

private theorem checkIndices (tokens : List (Token n)) (count size : Nat)
    (bound : count + (tokens.flatMap Token.source).length ≤ size) :
    let left := tokens.reverse.flatMap Token.crossed ++ bodyStart :: ticks count
    let start := R left (blanks (Reserve.reserveSize Reserve.extraPerBit size) ++ [sentinel])
    let accepted := tokens.all (IndexValidation.inRange count)
    ∃ out, IndexValidation.markedMachine.runFrom (IndexValidation.markedFuel size) IndexValidation.markedMachine.start start =
      some (accepted, out) ∧ (accepted = true → out = start.pad 1 0) := by
  dsimp only
  rw [reserveFrame]
  obtain ⟨out, ran, kept⟩ := IndexValidation.markedMachine_run tokens count size
    (blanks ((Reserve.extraPerBit + 1) * size) ++ [sentinel]) bound
  refine ⟨out, ran, fun accepted => (kept accepted).trans ?_⟩
  simp [AlphabetTape.pad, AlphabetTape.pointRight, AlphabetTape.readSide]

private theorem markedFuel_mono {count largerCount size largerSize space : Nat}
    (header : count ≤ largerCount) (body : size ≤ largerSize) : markedFuel count size space ≤ markedFuel largerCount largerSize space := by
  have round : roundFuel (size + space) size ≤ roundFuel (largerSize + space) largerSize := by
    unfold roundFuel tokenFuel shuttleFuel
    omega
  have passes := Nat.mul_le_mul (Nat.add_le_add_right body 1) round
  have check : finishFuel count (size + space) size ≤ finishFuel largerCount (largerSize + space) largerSize := by
    unfold finishFuel
    omega
  exact Nat.add_le_add passes check

/-- For every sequence of canonical tokens over the declared signature, the
validator checks the whole formula structure, including excess operands. -/
theorem validate_run (tokens : List (Token n)) :
    let body := tokens.flatMap Token.source
    let input := List.replicate n true ++ false :: body
    ∃ accepted out, validate.runFrom (fuel input.length) validate.start (AlphabetTape.binaryInput 5 input) = some (accepted, out) ∧
      (accepted = true ↔ ∃ p : Guarded.Guarded n, encodeSyntax p = body) ∧
      (accepted = true → ∃ l r, out = (AlphabetTape.binaryInput 5 input).pad l r) ∧ (accepted = false → out.head = 0) := by
  dsimp only
  let body := tokens.flatMap Token.source
  let input := List.replicate n true ++ false :: body
  let size := input.length
  let space := Reserve.reserveSize Reserve.extraPerBit size
  have shape : size = n + 1 + body.length := by simp [size, input, Nat.add_assoc, Nat.add_comm]
  have headerBound : n ≤ size := by omega
  have bodyBound : body.length ≤ size := by omega
  have scanBound := scanFuel_le headerBound bodyBound
  have first := scanCanonical tokens n
  obtain ⟨indexed, rangeCheck, atEnd⟩ := checkIndices tokens n size (by change n + body.length ≤ size; omega)
  have all := IndexValidation.all_inRange tokens
  rw [all, atEnd all] at rangeCheck
  obtain ⟨accepted, out, checked, syntaxOK, restore, _⟩ := marked_run tokens space
  obtain ⟨leftPad, _, operands⟩ := marked.runFrom_leftBlank checked
  have afterScan := IndexValidation.markedMachine.link_continue marked operandEntry rangeCheck rfl operands
  have joined := markInput.link_continue checkMarked validateEntry first rfl afterScan
  obtain ⟨final, finished, same, blank⟩ := cleanup joined
  have markedBound := markedFuel_mono (space := space) headerBound bodyBound
  have prefixBound := Nat.add_le_add (Reserve.fuel_quadratic Reserve.extraPerBit size) scanBound
  have bound : Reserve.fuel Reserve.extraPerBit size + (n + 2 + boundaryFuel body.length) +
      (IndexValidation.markedFuel size + markedFuel n body.length space) + 2 ≤ fuel size := by
    unfold fuel
    rw [Nat.add_assoc _ (IndexValidation.markedFuel size) (markedFuel size size space)]
    exact Nat.add_le_add_right (Nat.add_le_add prefixBound (Nat.add_le_add_left markedBound _)) 2
  obtain ⟨extra, widened⟩ := Nat.exists_eq_add_of_le bound
  refine ⟨accepted, final, ?_, syntaxOK, ?_, blank⟩
  · change validate.runFrom (fuel size) validate.start (AlphabetTape.binaryInput 5 input) = _
    rw [widened]
    exact validate.runFrom_add finished extra
  · intro ok
    obtain ⟨rightPad, restored⟩ := restore ok
    refine ⟨leftPad + 1, rightPad, ?_⟩
    rw [same ok, restored]
    simp [AlphabetTape.pad, List.append_assoc, List.replicate_succ]

def machine : Machine := validate.fromBinary.seqWhen (AlphabetMachine.projector 5).machine id

def binaryFuel (size : Nat) : Nat := 56 * (size + 2) ^ 2 + 28 * fuel size + 21 * (8 * size + 2) ^ 2

theorem binaryFuel_polynomial : Complexity.HasPolyBound binaryFuel := by
  let input := Complexity.HasPolyBound.argument
  let const := Complexity.HasPolyBound.const
  let add := @Complexity.HasPolyBound.add
  let mul := @Complexity.HasPolyBound.mul
  let pow := @Complexity.HasPolyBound.pow
  have linear (a b : Nat) : Complexity.HasPolyBound (fun n => a * n + b) :=
    add (mul (const a) input) (const b)
  have span : Complexity.HasPolyBound (fun n => n + Reserve.reserveSize Reserve.extraPerBit n) :=
    add input (linear (Reserve.extraPerBit + 1) 1)
  have twiceSpan := mul (const 2) span
  have twiceInput := mul (const 2) input
  have round : Complexity.HasPolyBound (fun n => roundFuel (n + Reserve.reserveSize Reserve.extraPerBit n) n) :=
    add (add span (const 3))
      (add (const 12) (add (add twiceSpan twiceInput) (const 8)))
  have finish : Complexity.HasPolyBound (fun n => finishFuel n (n + Reserve.reserveSize Reserve.extraPerBit n) n) :=
    add (add (add twiceSpan input) input) (const 10)
  have marked : Complexity.HasPolyBound (fun n => markedFuel n n (Reserve.reserveSize Reserve.extraPerBit n)) :=
    add (mul (add input (const 1)) round) finish
  have reserve := mul (const (24 * (Reserve.extraPerBit + 2))) (pow (add input (const 1)) 2)
  have scan := add (add input (const 2)) (mul (const 4) (pow (add input (const 2)) 3))
  have work : Complexity.HasPolyBound fuel := add (add (add (add reserve scan) IndexValidation.markedFuel_polynomial) marked) (const 2)
  have pack := mul (const 56) (pow (add input (const 2)) 2)
  have unpack := mul (const 21) (pow (linear 8 2) 2)
  exact add (add pack (mul (const 28) work)) unpack

private theorem encoded_blank (out : AlphabetTape 7) (blank : out.head = 0) : out.encoded.output = [] := by
  have first : out.encoded.head = .blank := by
    unfold AlphabetTape.encoded Tape.pointRight
    rw [blank, AlphabetTape.block_blank]
    rfl
  simp [Tape.output, Tape.readBits, first]

private theorem formulaAtHeader (n : Nat) (body : Word) :
    (∃ p : Guarded.Guarded n, encodeSyntax p = body) ↔
      ∃ (m : Nat) (p : Guarded.Guarded m), encode m p = List.replicate n true ++ false :: body := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨n, p, rfl⟩
  · rintro ⟨m, p, shape⟩
    have fields := congrArg unary shape
    simp only [encode, unary_replicate, Option.some.injEq, Prod.mk.injEq] at fields
    obtain ⟨rfl, form⟩ := fields
    exact ⟨p, form⟩

private theorem compiledValidation_run (validator : AlphabetMachine 7) (work : Nat) (input : Word)
    {accepted : Bool} {tape : AlphabetTape 7}
    (ran : validator.runFrom work validator.start (AlphabetTape.binaryInput 5 input) = some (accepted, tape))
    (preserved : accepted = true → ∃ leftPad rightPad, tape = (AlphabetTape.binaryInput 5 input).pad leftPad rightPad)
    (blank : accepted = false → tape.head = 0) :
    let budget := 56 * (input.length + 2) ^ 2 + 28 * work + 21 * (8 * input.length + 2) ^ 2
    ∃ out, (validator.fromBinary.seqWhen (AlphabetMachine.projector 5).machine id).run budget input = some (accepted, out) ∧
      (accepted = true → out.SameContents (Tape.input input)) ∧ (accepted = false → out.output = []) := by
  dsimp only
  let size := input.length
  let result := validator.fromBinary.seqWhen (AlphabetMachine.projector 5).machine id
  obtain ⟨actual, executed, contents⟩ := validator.fromBinary_run ran
  have packed := (AlphabetMachine.packer 5).time_quadratic size
  have binaryBound : (AlphabetMachine.packer 5).time size + work * AlphabetMachine.instructionBound 7 ≤
      56 * (size + 2) ^ 2 + 28 * work := by
    change _ + work * 28 ≤ _
    rw [Nat.mul_comm work 28]
    exact Nat.add_le_add_right packed _
  cases accepted with
  | false =>
    have halted := validator.fromBinary.seqWhen_stop (AlphabetMachine.projector 5).machine id executed rfl
    have enough := Nat.le_trans binaryBound (Nat.le_add_right _ (21 * (8 * size + 2) ^ 2))
    exact ⟨actual, result.run_mono enough halted, by simp, fun _ => contents.output_eq.trans (encoded_blank tape (blank rfl))⟩
  | true =>
    obtain ⟨leftPad, rightPad, rfl⟩ := preserved rfl
    have ready := contents.trans (((AlphabetTape.binaryInput 5 input).encoded_pad leftPad rightPad).trans (AlphabetTape.encoded_binaryInput 5 input))
    obtain ⟨decoded, decoding, output⟩ := (AlphabetMachine.projector 5).machine_run (AlphabetTape.packedWord 5 input)
    rw [AlphabetMachine.projector_run] at decoding output
    obtain ⟨out, ranDecoder, same⟩ := (AlphabetMachine.projector 5).machine.runFrom_sameContents ready.symm decoding
    have joined := validator.fromBinary.seqWhen_continue (AlphabetMachine.projector 5).machine id executed rfl ranDecoder
    have decodeBound := (AlphabetMachine.projector 5).time_quadratic (AlphabetTape.packedWord 5 input).length
    change (AlphabetMachine.projector 5).time (AlphabetTape.packedWord 5 input).length ≤
      21 * ((AlphabetTape.packedWord 5 input).length + 2) ^ 2 at decodeBound
    have packedLength : (AlphabetTape.packedWord 5 input).length = 8 * size :=
      (AlphabetTape.packedWord_length 5 input).trans (Nat.mul_comm size 8)
    rw [show 21 * ((AlphabetTape.packedWord 5 input).length + 2) ^ 2 = 21 * (8 * size + 2) ^ 2 by rw [packedLength]] at decodeBound
    have enough := Nat.add_le_add binaryBound decodeBound
    exact ⟨out, result.run_mono enough joined, fun _ => same.symm.trans output, by simp⟩

/-- On any canonically tokenized body with in-range indices, preserve the
original binary input on success and expose the empty output on failure. -/
theorem machine_run (tokens : List (Token n)) :
    let input := List.replicate n true ++ false :: tokens.flatMap Token.source
    ∃ accepted out, machine.run (binaryFuel input.length) input = some (accepted, out) ∧
      (accepted = true ↔ ∃ (m : Nat) (p : Guarded.Guarded m), encode m p = input) ∧
      (accepted = true → out.SameContents (Tape.input input)) ∧ (accepted = false → out.output = []) := by
  dsimp only
  let body := tokens.flatMap Token.source
  let input := List.replicate n true ++ false :: body
  obtain ⟨accepted, tape, ran, syntaxOK, kept, blank⟩ := validate_run tokens
  obtain ⟨out, executed, preserved, cleared⟩ := compiledValidation_run validate (fuel input.length) input ran kept blank
  exact ⟨accepted, out, executed, syntaxOK.trans (formulaAtHeader n body), preserved, cleared⟩

private theorem machine_lexical_failure (input : Word) (scanTime : Nat) (tape : AlphabetTape 7)
    (bound : scanTime ≤ input.length + 2 + 4 * (input.length + 2) ^ 3)
    (failed : markInput.runFrom (Reserve.fuel Reserve.extraPerBit input.length + scanTime) markInput.start
      (AlphabetTape.binaryInput 5 input) = some (false, tape)) :
    ∃ out, machine.run (binaryFuel input.length) input = some (false, out) ∧ out.output = [] := by
  let size := input.length
  have stopped := markInput.link_stop checkMarked validateEntry failed rfl
  obtain ⟨out, finished, _, clear⟩ := cleanup stopped
  have first : Reserve.fuel Reserve.extraPerBit size + scanTime ≤
      24 * (Reserve.extraPerBit + 2) * (size + 1) ^ 2 + (size + 2 + 4 * (size + 2) ^ 3) :=
    Nat.add_le_add (Reserve.fuel_quadratic Reserve.extraPerBit size) bound
  have budget : Reserve.fuel Reserve.extraPerBit size + scanTime + 2 ≤ fuel size := by unfold fuel; omega
  obtain ⟨more, widened⟩ := Nat.exists_eq_add_of_le budget
  have ran : validate.runFrom (fuel size) validate.start (AlphabetTape.binaryInput 5 input) = some (false, out) := by
    rw [widened]
    exact validate.runFrom_add finished more
  obtain ⟨result, decoded, _, empty⟩ := compiledValidation_run validate (fuel size) input ran (by simp) clear
  exact ⟨result, decoded, empty rfl⟩

/-- A missing signature separator is detected before the operand check.
The three-symbol machine rejects with an empty output. -/
theorem machine_missing_header (input : Word) (absent : unary input = none) :
    ∃ out, machine.run (binaryFuel input.length) input = some (false, out) ∧ out.output = [] := by
  let size := input.length
  let space := Reserve.reserveSize Reserve.extraPerBit size
  let right := blanks space ++ [sentinel]
  let tape := R (ticks size) right
  have blank : (R [] right).head = 0 := rfl
  have shape : cells input = ticks size := by
    change input.map bit = List.replicate input.length (bit true)
    exact (congrArg (List.map bit) (unary_none_eq_replicate absent)).trans List.map_replicate
  have reserve := Reserve.machine_run input
  change Reserve.machine.runFrom _ Reserve.machine.start (AlphabetTape.binaryInput 5 input) = some (true, R [] (cells input ++ right)) at reserve
  rw [shape] at reserve
  have noHeader := locateHeaderWith_missing_framed_run bodyStart size right blank
  have scan : scanInputBoundaries.runFrom (size + 2) scanInputBoundaries.start (R [] (ticks size ++ right)) = some (false, tape) := by
    unfold scanInputBoundaries
    exact (locateHeaderWith bodyStart).link_stop _ _ noHeader rfl
  have first := Reserve.machine.link_continue scanInputBoundaries (fun b => if b then some scanInputBoundaries.start else none)
    reserve rfl scan
  have scanBound : size + 2 ≤ size + 2 + 4 * (size + 2) ^ 3 := Nat.le_add_right _ _
  exact machine_lexical_failure input (size + 2) tape scanBound first

/-- A lexically malformed body is rejected with an empty output by the three-symbol machine. -/
theorem machine_malformed_body (input : Word) (count : Nat) (body : Word) (header : unary input = some (count, body))
    (bad : ¬ ∃ (n : Nat) (tokens : List (Token n)), body = tokens.flatMap Token.source) :
    ∃ out, machine.run (binaryFuel input.length) input = some (false, out) ∧ out.output = [] := by
  let size := input.length
  let space := Reserve.reserveSize Reserve.extraPerBit size
  let right := blanks space ++ [sentinel]
  have shape := unary_eq_some header
  have layout : cells input ++ right = ticks count ++ bit false :: (cells body ++ right) := by
    rw [shape]
    simp [List.map_append, List.map_replicate, List.append_assoc]
  have reserve := Reserve.machine_run input
  change Reserve.machine.runFrom _ Reserve.machine.start (AlphabetTape.binaryInput 5 input) = some (true, R [] (cells input ++ right)) at reserve
  rw [layout] at reserve
  obtain ⟨tape, rejected⟩ := scanInputBoundaries_malformed_body count body right rfl bad
  have first := Reserve.machine.link_continue scanInputBoundaries (fun b => if b then some scanInputBoundaries.start else none)
    reserve rfl rejected
  have length : input.length = count + 1 + body.length := by
    rw [shape, List.length_append, List.length_replicate, List.length_cons]
    omega
  have bodyBound : body.length ≤ input.length := by omega
  have lexBound := Nat.le_trans (boundaryFuel_cubic body.length)
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.add_le_add_right bodyBound 2) 3))
  have scanBound : count + 2 + boundaryFuel body.length ≤ size + 2 + 4 * (size + 2) ^ 3 := by dsimp [size]; omega
  exact machine_lexical_failure input _ tape scanBound first

theorem machine_out_of_range (tokens : List (Token n)) (count : Nat)
    (outside : tokens.all (IndexValidation.inRange count) = false) :
    let input := List.replicate count true ++ false :: tokens.flatMap Token.source
    ∃ out, machine.run (binaryFuel input.length) input = some (false, out) ∧ out.output = [] := by
  dsimp only
  let body := tokens.flatMap Token.source
  let input := List.replicate count true ++ false :: body
  let size := input.length
  have shape : size = count + 1 + body.length := by
    simp only [size, input, List.length_append, List.length_replicate, List.length_cons]
    omega
  have first := scanCanonical tokens count
  obtain ⟨indexed, checked, _⟩ := checkIndices tokens count size (show count + body.length ≤ size by omega)
  rw [outside] at checked
  have failed := IndexValidation.markedMachine.link_stop marked operandEntry checked rfl
  have stopped := markInput.link_continue checkMarked validateEntry first rfl failed
  obtain ⟨out, finished, _, clear⟩ := cleanup stopped
  have scanBound := scanFuel_le (show count ≤ size by omega) (show body.length ≤ size by omega)
  have phaseBound := Nat.add_le_add (Reserve.fuel_quadratic Reserve.extraPerBit size) scanBound
  have bound : Reserve.fuel Reserve.extraPerBit size + (count + 2 + boundaryFuel body.length) +
      IndexValidation.markedFuel size + 2 ≤ fuel size := by unfold fuel; omega
  obtain ⟨extra, budget⟩ := Nat.exists_eq_add_of_le bound
  have ran : validate.runFrom (fuel size) validate.start (AlphabetTape.binaryInput 5 input) = some (false, out) := by
    rw [budget]
    exact validate.runFrom_add finished extra
  obtain ⟨result, executed, _, empty⟩ := compiledValidation_run validate (fuel size) input ran (by simp) clear
  exact ⟨result, executed, empty rfl⟩

private theorem machine_accepts_formula (p : Guarded.Guarded n) :
    let input := encode n p
    ∃ out, machine.run (binaryFuel input.length) input = some (true, out) := by
  have scanned := (scan_iff_formula (input := encodeSyntax p)).mpr ⟨p, rfl, rfl⟩
  obtain ⟨tokens, _, source, _, _, _⟩ := scan_plan scanned
  obtain ⟨ok, out, ran, valid, _, _⟩ := machine_run tokens
  rw [source] at ran valid
  have yes : ok = true := valid.mpr ⟨n, p, rfl⟩
  exact ⟨out, yes ▸ ran⟩

private theorem rejection_excludes_formula {input : Word} {out : Tape}
    (rejected : machine.run (binaryFuel input.length) input = some (false, out)) :
    ¬ ∃ (n : Nat) (p : Guarded.Guarded n), encode n p = input := by
  rintro ⟨n, p, rfl⟩
  obtain ⟨other, accepted⟩ := machine_accepts_formula p
  exact Bool.noConfusion (congrArg Prod.fst (Option.some.inj (rejected.symm.trans accepted)))

/-- The validator decides the exact encoding predicate on all binary words.
    Success preserves the input and failure exposes the empty word. -/
theorem machine_total (input : Word) :
    ∃ accepted out, machine.run (binaryFuel input.length) input = some (accepted, out) ∧
      (accepted = true ↔ ∃ (n : Nat) (p : Guarded.Guarded n), encode n p = input) ∧
      (accepted = true → out.SameContents (Tape.input input)) ∧ (accepted = false → out.output = []) := by
  have reject (out : Tape) (ran : machine.run (binaryFuel input.length) input = some (false, out))
      (empty : out.output = []) : ∃ accepted out, machine.run (binaryFuel input.length) input = some (accepted, out) ∧
      (accepted = true ↔ ∃ (n : Nat) (p : Guarded.Guarded n), encode n p = input) ∧
      (accepted = true → out.SameContents (Tape.input input)) ∧ (accepted = false → out.output = []) :=
    ⟨false, out, ran, by simp [rejection_excludes_formula ran], by simp, fun _ => empty⟩
  cases header : unary input with
  | none =>
    obtain ⟨out, ran, empty⟩ := machine_missing_header input header
    exact reject out ran empty
  | some parsed =>
    obtain ⟨count, body⟩ := parsed
    by_cases tokensExist : ∃ (m : Nat) (tokens : List (Token m)), body = tokens.flatMap Token.source
    · obtain ⟨m, tokens, source⟩ := tokensExist
      have shape := (unary_eq_some header).trans (congrArg (fun w => List.replicate count true ++ false :: w) source)
      cases rangeCheck : tokens.all (IndexValidation.inRange count) with
      | true =>
        obtain ⟨declared, consistent⟩ := IndexValidation.sources_at_declared_count tokens count rangeCheck
        rw [shape, ← consistent]
        exact machine_run declared
      | false =>
        obtain ⟨out, ran, empty⟩ := machine_out_of_range tokens count rangeCheck
        rw [← shape] at ran
        exact reject out ran empty
    · obtain ⟨out, ran, empty⟩ := machine_malformed_body input count body header tokensExist
      exact reject out ran empty

end FO2PO.Decoding.GuardedWord.ArityValidation

import FO2PO.AlphabetProgram

/-! Connect finite-alphabet subroutines without moving the head at a call boundary. -/
namespace FO2PO.Statements.AlphabetMachine

@[simp] private theorem stay_head (t : AlphabetTape k) : t.move t.head .stay = t := by cases t; rfl

theorem runFrom_with_start (M : AlphabetMachine k) (start : Fin M.states) (fuel : Nat)
    (q : Fin M.states) (t : AlphabetTape k) :
    ({ M with start := start }).runFrom fuel q t = M.runFrom fuel q t := by
  induction fuel generalizing q t with
  | zero => rfl
  | succ n ih =>
    rw [runFrom.eq_2 { M with start := start } q t n, runFrom.eq_2 M q t n]
    cases M.transition q t.head
    · rfl
    · exact ih _ _

/-- A halt of `M` can continue at any entry state of `N`. -/
def link (M N : AlphabetMachine k) (entry : Bool → Option (Fin N.states)) : AlphabetMachine k where
  states := M.states + N.states
  start := M.start.castAdd N.states
  transition := Fin.addCases
    (fun q a => match M.transition q a with
      | .step r b d => .step (r.castAdd N.states) b d
      | .halt result => match entry result with
        | none => .halt result
        | some r => .step (r.natAdd M.states) a .stay)
    (fun q a => match N.transition q a with
      | .step r b d => .step (r.natAdd M.states) b d
      | .halt result => .halt result)

theorem link_right (M N : AlphabetMachine k) (entry : Bool → Option (Fin N.states))
    (fuel : Nat) (q : Fin N.states) (t : AlphabetTape k) :
    (M.link N entry).runFrom fuel (q.natAdd M.states) t = N.runFrom fuel q t := by
  induction fuel generalizing q t with
  | zero => rfl
  | succ fuel ih =>
    simp only [runFrom, link, Fin.addCases_right]
    cases N.transition q t.head
    · rfl
    · exact ih _ _

theorem link_stop (M N : AlphabetMachine k) (entry : Bool → Option (Fin N.states))
    {fuel : Nat} {q : Fin M.states} {s t : AlphabetTape k} {answer : Bool}
    (first : M.runFrom fuel q s = some (answer, t)) (stop : entry answer = none) :
    (M.link N entry).runFrom fuel (q.castAdd N.states) s = some (answer, t) := by
  induction fuel generalizing q s with
  | zero => simp [runFrom] at first
  | succ fuel ih =>
    refine (runFrom.eq_2 (M.link N entry) (q.castAdd N.states) s fuel).trans ?_
    simp only [link, Fin.addCases_left]
    simp only [runFrom] at first
    cases action : M.transition q s.head with
    | halt b =>
      have result : some (b, s) = some (answer, t) := by simpa only [action] using first
      have equal : b = answer := congrArg Prod.fst (Option.some.inj result)
      subst b
      simpa only [stop] using result
    | step r a d => exact ih (by simpa only [action] using first)

theorem link_continue (M N : AlphabetMachine k) (entry : Bool → Option (Fin N.states))
    {before after : Nat} {q : Fin M.states} {r : Fin N.states} {s t u : AlphabetTape k} {a b : Bool}
    (first : M.runFrom before q s = some (a, t)) (go : entry a = some r)
    (second : N.runFrom after r t = some (b, u)) :
    (M.link N entry).runFrom (before + after) (q.castAdd N.states) s = some (b, u) := by
  induction before generalizing q s with
  | zero => simp [runFrom] at first
  | succ before ih =>
    rw [Nat.succ_add]
    refine (runFrom.eq_2 (M.link N entry) (q.castAdd N.states) s (before + after)).trans ?_
    simp only [link, Fin.addCases_left]
    simp only [runFrom] at first
    cases action : M.transition q s.head with
    | halt c =>
      have result := Option.some.inj (show some (c, s) = some (a, t) by simpa only [action] using first)
      have sameAnswer : c = a := congrArg Prod.fst result
      have sameTape : s = t := congrArg Prod.snd result
      subst c
      subst s
      simp only [go, stay_head]
      change (M.link N entry).runFrom (before + after) (r.natAdd M.states) t = _
      rw [link_right, Nat.add_comm before after]
      exact N.runFrom_add second before
    | step r a d => exact ih (by simpa only [action] using first)

/-- Preserve the computation and replace its returned Boolean. -/
def withAnswer (M : AlphabetMachine k) (answer : Bool) : AlphabetMachine k where
  states := M.states
  start := M.start
  transition q a := match M.transition q a with
    | .step next write direction => .step next write direction
    | .halt _ => .halt answer

theorem withAnswer_run (M : AlphabetMachine k) (answer : Bool) {fuel : Nat} {q : Fin M.states}
    {fromTape dest : AlphabetTape k} {ignored : Bool}
    (run : M.runFrom fuel q fromTape = some (ignored, dest)) :
    (M.withAnswer answer).runFrom fuel q fromTape = some (answer, dest) := by
  induction fuel generalizing q fromTape with
  | zero => simp [runFrom] at run
  | succ fuel ih =>
    rw [runFrom.eq_2 M q fromTape fuel] at run
    rw [runFrom.eq_2 (M.withAnswer answer) q fromTape fuel]
    cases instruction : M.transition q fromTape.head with
    | halt b =>
      simp only [instruction, Option.some.injEq, Prod.mk.injEq] at run
      simp only [withAnswer, instruction]
      exact congrArg (fun tape => some (answer, tape)) run.2
    | step next cell direction =>
      simp only [withAnswer, instruction]
      exact ih (by simpa only [instruction] using run)

/-- Restart a subroutine when its result and the cell under its head request another pass. -/
def repeatWhen (M : AlphabetMachine k) (again : Bool → Cell k → Bool) : AlphabetMachine k where
  states := M.states
  start := M.start
  transition q a := match M.transition q a with
    | .step r b d => .step r b d
    | .halt result => if again result a then .step M.start a .stay else .halt result

theorem repeat_stop (M : AlphabetMachine k) (again : Bool → Cell k → Bool)
    {fuel : Nat} {q : Fin M.states} {s t : AlphabetTape k} {a : Bool}
    (first : M.runFrom fuel q s = some (a, t)) (stop : again a t.head = false) :
    (M.repeatWhen again).runFrom fuel q s = some (a, t) := by
  induction fuel generalizing q s with
  | zero => simp [runFrom] at first
  | succ fuel ih =>
    refine (runFrom.eq_2 (M.repeatWhen again) q s fuel).trans ?_
    simp only [repeatWhen]
    simp only [runFrom] at first
    cases action : M.transition q s.head with
    | halt b =>
      have result := Option.some.inj (show some (b, s) = some (a, t) by simpa only [action] using first)
      cases result
      simp [stop]
    | step r b d => exact ih (by simpa only [action] using first)

theorem repeat_continue (M : AlphabetMachine k) (again : Bool → Cell k → Bool)
    {before after : Nat} {q : Fin M.states} {s t u : AlphabetTape k} {a b : Bool}
    (first : M.runFrom before q s = some (a, t)) (go : again a t.head = true)
    (second : (M.repeatWhen again).runFrom after M.start t = some (b, u)) :
    (M.repeatWhen again).runFrom (before + after) q s = some (b, u) := by
  induction before generalizing q s with
  | zero => simp [runFrom] at first
  | succ before ih =>
    rw [Nat.succ_add]
    refine (runFrom.eq_2 (M.repeatWhen again) q s (before + after)).trans ?_
    simp only [repeatWhen]
    simp only [runFrom] at first
    cases action : M.transition q s.head with
    | halt c =>
      have result := Option.some.inj (show some (c, s) = some (a, t) by simpa only [action] using first)
      cases result
      simp only [go, ite_true, stay_head, Nat.add_comm before after]
      exact (M.repeatWhen again).runFrom_add second before
    | step r c d => exact ih (by simpa only [action] using first)

end FO2PO.Statements.AlphabetMachine

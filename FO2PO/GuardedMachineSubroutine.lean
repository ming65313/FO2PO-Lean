import FO2PO.AlphabetProgram
import FO2PO.GuardedAlternation

/-! Install a deterministic finite-alphabet subroutine in a bounded
alternating program. A halt returns its Boolean answer through the choice
of continuation state. -/
namespace FO2PO.Guarded.Alternation.Subroutine

open FO2PO.Statements (AlphabetMachine AlphabetTape Direction)

def contents (t : AlphabetTape k) : List (FO2PO.Statements.Cell k) :=
  t.left.reverse ++ t.head :: t.right

def span (t : AlphabetTape k) : Nat := (contents t).length

theorem span_eq (t : AlphabetTape k) : span t = t.left.length + t.right.length + 1 := by
  simp only [span, contents, List.length_append, List.length_reverse, List.length_cons]
  omega

private def room (t : AlphabetTape k) : Direction → Prop
  | .left => t.left ≠ []
  | .right => t.right ≠ []
  | .stay => True

private theorem span_move (t : AlphabetTape k) (write : FO2PO.Statements.Cell k) (dir : Direction) :
    span t ≤ span (t.move write dir) ∧
      (span (t.move write dir) = span t → room t dir) := by
  obtain ⟨left, head, right⟩ := t
  cases dir with
  | left =>
    cases left <;> simp [span_eq, room, AlphabetTape.move, AlphabetTape.readSide] <;> omega
  | right =>
    cases right <;> simp [span_eq, room, AlphabetTape.move, AlphabetTape.readSide] <;> omega
  | stay => simp [span_eq, room, AlphabetTape.move]

private theorem move_head (t : AlphabetTape k) (write : FO2PO.Statements.Cell k) (dir : Direction)
    (fits : room t dir) : Addresses.movesTo dir t.left.length (t.move write dir).left.length := by
  obtain ⟨left, head, right⟩ := t
  cases dir with
  | left => cases left <;> simp_all [room, Addresses.movesTo, AlphabetTape.move, AlphabetTape.readSide]
  | right => simp [Addresses.movesTo, AlphabetTape.move]
  | stay => rfl

private theorem contents_move (t : AlphabetTape k) (write : FO2PO.Statements.Cell k) (dir : Direction)
    (fits : room t dir) : contents (t.move write dir) = (contents t).set t.left.length write := by
  obtain ⟨left, head, right⟩ := t
  have update : (contents (⟨left, head, right⟩ : AlphabetTape k)).set left.length write =
      left.reverse ++ write :: right := by
    unfold contents
    rw [List.set_append_right _ _ (by simp), List.length_reverse, Nat.sub_self]
    rfl
  rw [update]
  cases dir with
  | left =>
    cases left <;> simp_all [room, contents, AlphabetTape.move, AlphabetTape.readSide, List.reverse_cons]
  | right =>
    cases right <;> simp_all [room, contents, AlphabetTape.move, AlphabetTape.readSide, List.reverse_cons]
  | stay => rfl

def config (t : AlphabetTape k) (fit : span t = 2 ^ width) (state : Fin states) :
    Config width states (k + 1) where
  head := ⟨t.left.length, by rw [← fit, span_eq]; omega⟩
  tape i := (contents t).getD i.val 0
  state := state

@[simp] theorem config_read (t : AlphabetTape k) (fit : span t = 2 ^ width) (state : Fin states) :
    (config t fit state).tape (config t fit state).head = t.head := by
  change (contents t).getD t.left.length 0 = t.head
  rw [contents, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self]
  rfl

private theorem config_move (t : AlphabetTape k) (fit : span t = 2 ^ width) (state next : Fin states)
    (write : FO2PO.Statements.Cell k) (dir : Direction) (fits : room t dir)
    (fitNext : span (t.move write dir) = 2 ^ width) :
    Step (config t fit state) ⟨write, next, dir⟩ (config (t.move write dir) fitNext next) := by
  refine ⟨move_head t write dir fits, ?_⟩
  simp only [Config.after, config, Config.mk.injEq, and_true]
  funext i
  change (contents (t.move write dir)).getD i.val 0 =
    if i = (config t fit state).head then write else (contents t).getD i.val 0
  rw [contents_move t write dir fits]
  have inside : t.left.length < (contents t).length := by
    change t.left.length < span t
    rw [span_eq]
    omega
  have atHead : t.left.length = i.val ↔ i = (config t fit state).head :=
    ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, inside, atHead, ↓reduceIte]
  split <;> rfl

theorem config_return (t : AlphabetTape k) (fit : span t = 2 ^ width) (state next : Fin states) :
    Step (config t fit state) ⟨t.head, next, .stay⟩ (config t fit next) := by
  refine ⟨rfl, ?_⟩
  simp only [Config.after, config, Config.mk.injEq, and_true]
  funext i
  change (config t fit state).tape i =
    if i = (config t fit state).head then t.head else (config t fit state).tape i
  by_cases h : i = (config t fit state).head
  · subst i
    simp
  · simp only [ite_eq_right h]

def command (M : AlphabetMachine k) (entry : Fin M.states → Fin states) (leave : Bool → Fin states)
    (q : Fin M.states) (a : Fin (k + 1)) : Action states (k + 1) :=
  match M.transition q a with
  | .step next write direction => ⟨write, entry next, direction⟩
  | .halt value => ⟨a, leave value, .stay⟩

structure Installed (M : AlphabetMachine k) (P : Program states (k + 1)) where
  entry : Fin M.states → Fin states
  leave : Bool → Fin states
  kind : ∀ q, P.kind (entry q) = .existential
  transition : ∀ q a b, P.transition (entry q) a b = command M entry leave q a

/-- The controller may call any subroutine state and, on return, sees the
same tape and head at its chosen continuation. -/
def install (M : AlphabetMachine k) (controller : Nat) (kind : Fin controller → Kind)
    (transition : Fin controller → Fin (k + 1) → Bool → Action (M.states + controller) (k + 1))
    (start : Fin controller) (resume : Bool → Fin controller) (input : Bool → Fin (k + 1)) :
    Program (M.states + controller) (k + 1) where
  kind := Fin.addCases (fun _ => .existential) kind
  transition q a b := Fin.addCases
    (fun substate => command M (·.castAdd controller) (fun answer => (resume answer).natAdd M.states) substate a)
    (fun q => transition q a b) q
  start := start.natAdd M.states
  blank := 0
  inputSymbol := input

def installed (M : AlphabetMachine k) (controller : Nat) (kind : Fin controller → Kind)
    (transition : Fin controller → Fin (k + 1) → Bool → Action (M.states + controller) (k + 1))
    (start : Fin controller) (resume : Bool → Fin controller) (input : Bool → Fin (k + 1)) :
    Installed M (install M controller kind transition start resume input) where
  entry q := q.castAdd controller
  leave b := (resume b).natAdd M.states
  kind q := by simp [install]
  transition q a b := by simp [install]

structure Edge (P : Program states symbols) (c d : Config width states symbols) : Prop where
  kind : P.kind c.state = .existential
  step : ∀ branch, Step c (P.action c branch) d

theorem step_unique {c d e : Config width states symbols} {a : Action states symbols}
    (first : Step c a d) (second : Step c a e) : d = e := by
  have same : d.head = e.head := Fin.ext (by
    have f := first.1
    have s := second.1
    cases dir : a.direction <;> simp only [Addresses.movesTo, dir] at f s <;> omega)
  rw [first.2, second.2, same]

theorem Edge.accepts_iff {P : Program states symbols} {c d : Config width states symbols}
    (edge : Edge P c d) : Accepts P c ↔ Accepts P d := by
  constructor
  · intro accept
    cases accept with
    | accept halt => rw [edge.kind] at halt; cases halt
    | existential branch _ step rest =>
      exact step_unique step (edge.step branch) ▸ rest
    | universal both _ _ _ _ => rw [edge.kind] at both; cases both
  · exact .existential false edge.kind (edge.step false)

inductive Segment (P : Program states symbols) :
    Nat → Config width states symbols → Config width states symbols → Prop where
  | nil (c) : Segment P 0 c c
  | cons {count c d e} : Edge P c d → Segment P count d e → Segment P (count + 1) c e

theorem Segment.accepts_iff {P : Program states symbols} {count} {c d : Config width states symbols}
    (segment : Segment P count c d) : Accepts P c ↔ Accepts P d := by
  induction segment with
  | nil => rfl
  | cons edge _ ih => exact edge.accepts_iff.trans ih

theorem Segment.trans {P : Program states symbols} {m n} {c d e : Config width states symbols}
    (first : Segment P m c d) (second : Segment P n d e) : Segment P (m + n) c e := by
  induction first with
  | nil => simpa using second
  | cons edge _ ih =>
    rw [Nat.succ_add]
    exact .cons edge (ih second)

private theorem prepend {P : Program states symbols} {count} {c d e : Config width states symbols}
    (edge : Edge P c d) (path : ReachableIn P d count e) : ReachableIn P c (count + 1) e := by
  induction path with
  | initial => exact .step false .initial (.inl edge.kind) (edge.step false)
  | step branch _ live step ih => exact .step branch ih live step

theorem Segment.reachable {P : Program states symbols} {count} {c d : Config width states symbols}
    (segment : Segment P count c d) : ReachableIn P c count d := by
  induction segment with
  | nil => exact .initial
  | cons edge _ ih => exact prepend edge ih

theorem first_edge {P : Program states symbols} {count} {c e : Config width states symbols}
    (path : ReachableIn P c count e) (positive : 0 < count) :
    ∃ d branch, Step c (P.action c branch) d ∧ ReachableIn P d (count - 1) e := by
  induction path with
  | initial => omega
  | @step steps cur next branch path live step ih =>
    cases steps with
    | zero =>
      cases path
      exact ⟨next, branch, step, .initial⟩
    | succ steps =>
      obtain ⟨d, firstBranch, first, rest⟩ := ih (by omega)
      exact ⟨d, firstBranch, first, .step branch rest live step⟩

/-- Every path long enough to return from the subroutine factors through
the returned configuration, even if it took different Boolean branches. -/
theorem Segment.after_return {P : Program states symbols} {count} {c d : Config width states symbols}
    (segment : Segment P count c d) {length} {e : Config width states symbols}
    (path : ReachableIn P c length e) (longEnough : count ≤ length) :
    ReachableIn P d (length - count) e := by
  induction segment generalizing length e with
  | nil => simpa using path
  | @cons count c mid d edge _ ih =>
    obtain ⟨next, branch, first, rest⟩ := first_edge path (by omega)
    have same := step_unique first (edge.step branch)
    subst next
    simpa only [Nat.sub_sub, Nat.add_comm 1 count] using ih rest (by omega)

theorem terminal_path_zero {P : Program states symbols} {length} {c d : Config width states symbols}
    (terminal : P.kind c.state = .accept ∨ P.kind c.state = .reject)
    (path : ReachableIn P c length d) : length = 0 := by
  induction path with
  | initial => rfl
  | step _ path live _ ih =>
    cases ih
    cases path
    rcases terminal with halted | halted <;> simp [halted] at live

/-- A deterministic segment ending in a terminal state bounds every path
from its entry, including those that stop before reaching the terminal. -/
theorem Segment.bounds_paths {P : Program states symbols} {count} {c d : Config width states symbols}
    (segment : Segment P count c d) (terminal : P.kind d.state = .accept ∨ P.kind d.state = .reject)
    {length} {e : Config width states symbols} (path : ReachableIn P c length e) : length ≤ count := by
  apply Nat.le_of_not_gt
  intro tooLong
  have after := segment.after_return path (by omega)
  have zero := terminal_path_zero terminal after
  omega

private theorem run_span (M : AlphabetMachine k) {fuel} {q : Fin M.states}
    {t out : AlphabetTape k} {answer} (run : M.runFrom fuel q t = some (answer, out)) :
    span t ≤ span out := by
  induction fuel generalizing q t with
  | zero => simp [AlphabetMachine.runFrom] at run
  | succ fuel ih =>
    rw [AlphabetMachine.runFrom] at run
    cases instruction : M.transition q t.head with
    | halt bit => simp [instruction] at run; rcases run with ⟨_, rfl⟩; exact Nat.le_refl _
    | step next write direction =>
      rw [instruction] at run
      exact Nat.le_trans (span_move t write direction).1 (ih run)

theorem run_segment (M : AlphabetMachine k) {P : Program states (k + 1)} (sub : Installed M P)
    {fuel} {q : Fin M.states} {t out : AlphabetTape k} {answer}
    (fit : span t = 2 ^ width) (fitOut : span out = 2 ^ width)
    (run : M.runFrom fuel q t = some (answer, out)) :
    ∃ count ≤ fuel, Segment P count (config t fit (sub.entry q)) (config out fitOut (sub.leave answer)) := by
  induction fuel generalizing q t with
  | zero => simp [AlphabetMachine.runFrom] at run
  | succ fuel ih =>
    rw [AlphabetMachine.runFrom] at run
    cases instruction : M.transition q t.head with
    | halt bit =>
      simp [instruction] at run
      obtain ⟨rfl, rfl⟩ := run
      refine ⟨1, by omega, .cons ⟨sub.kind _, ?_⟩ (.nil _)⟩
      intro branch
      have action := sub.transition q t.head branch
      simp only [command, instruction] at action
      change Step (config t fit (sub.entry q))
        (P.transition (sub.entry q) ((config t fit (sub.entry q)).tape (config t fit (sub.entry q)).head) branch) _
      rw [config_read, action]
      exact config_return t fit (sub.entry q) (sub.leave bit)
    | step next write direction =>
      rw [instruction] at run
      have lower := (span_move t write direction).1
      have upper := run_span M run
      have fitNext : span (t.move write direction) = 2 ^ width := by omega
      have safe := (span_move t write direction).2 (fitNext.trans fit.symm)
      obtain ⟨count, bound, rest⟩ := ih fitNext run
      refine ⟨count + 1, by omega, .cons ⟨sub.kind _, ?_⟩ rest⟩
      intro branch
      have action := sub.transition q t.head branch
      simp only [command, instruction] at action
      change Step (config t fit (sub.entry q))
        (P.transition (sub.entry q) ((config t fit (sub.entry q)).tape (config t fit (sub.entry q)).head) branch) _
      rw [config_read, action]
      exact config_move t fit (sub.entry q) (sub.entry next) write direction safe fitNext

end FO2PO.Guarded.Alternation.Subroutine

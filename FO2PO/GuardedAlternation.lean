import FO2PO.GuardedAddresses
import FO2PO.GuardedMacros

/-! Configuration semantics for the guarded reduction from alternating tape
machines. A row stores one bounded configuration. Unscanned cells retain their
symbols and the prescribed action determines the written symbol and next head. -/
namespace FO2PO.Guarded.Alternation

open FO2PO.Statements (Direction Word)

inductive Kind where
  | existential | universal | accept | reject
  deriving DecidableEq

structure Action (states symbols : Nat) where
  write : Fin symbols
  next : Fin states
  direction : Direction

structure Program (states symbols : Nat) where
  kind : Fin states → Kind
  transition : Fin states → Fin symbols → Bool → Action states symbols
  start : Fin states
  blank : Fin symbols
  inputSymbol : Bool → Fin symbols

structure Config (width states symbols : Nat) where
  tape : Fin (2 ^ width) → Fin symbols
  head : Fin (2 ^ width)
  state : Fin states

def Program.initial (P : Program states symbols) (width : Nat) (w : Word) : Config width states symbols where
  tape i := (w[i.val]?).elim P.blank P.inputSymbol
  head := ⟨0, Nat.two_pow_pos _⟩
  state := P.start

def Config.after (c : Config width states symbols) (action : Action states symbols) (head : Fin (2 ^ width)) :
    Config width states symbols where
  tape i := if i = c.head then action.write else c.tape i
  head := head
  state := action.next

def Step (c : Config width states symbols) (action : Action states symbols) (d : Config width states symbols) : Prop :=
  Addresses.movesTo action.direction c.head.val d.head.val ∧ d = c.after action d.head

def Program.action (P : Program states symbols) (c : Config width states symbols) (branch : Bool) : Action states symbols :=
  P.transition c.state (c.tape c.head) branch

inductive Accepts (P : Program states symbols) : Config width states symbols → Prop where
  | accept {c} : P.kind c.state = .accept → Accepts P c
  | existential {c d} (branch : Bool) : P.kind c.state = .existential →
      Step c (P.action c branch) d → Accepts P d → Accepts P c
  | universal {c d₀ d₁} : P.kind c.state = .universal →
      Step c (P.action c false) d₀ → Accepts P d₀ →
      Step c (P.action c true) d₁ → Accepts P d₁ → Accepts P c

inductive Reachable (P : Program states symbols) (initial : Config width states symbols) : Config width states symbols → Prop where
  | initial : Reachable P initial initial
  | step {c d} (branch : Bool) : Reachable P initial c →
      (P.kind c.state = .existential ∨ P.kind c.state = .universal) →
      Step c (P.action c branch) d → Reachable P initial d

/-- A decreasing rank on the reachable configurations of this input. -/
structure Terminating (P : Program states symbols) (initial : Config width states symbols) where
  rank : Config width states symbols → Nat
  decreases : ∀ {c d} (branch : Bool), Reachable P initial c →
    (P.kind c.state = .existential ∨ P.kind c.state = .universal) →
    Step c (P.action c branch) d → rank d < rank c

inductive ReachableIn (P : Program states symbols) (initial : Config width states symbols) :
    Nat → Config width states symbols → Prop where
  | initial : ReachableIn P initial 0 initial
  | step {steps c d} (branch : Bool) : ReachableIn P initial steps c →
      (P.kind c.state = .existential ∨ P.kind c.state = .universal) →
      Step c (P.action c branch) d → ReachableIn P initial (steps + 1) d

private theorem reachable_length {P : Program states symbols} {initial c : Config width states symbols}
    (reachable : Reachable P initial c) : ∃ steps, ReachableIn P initial steps c := by
  induction reachable with
  | initial => exact ⟨0, .initial⟩
  | step branch _ live step ih =>
    obtain ⟨steps, path⟩ := ih
    exact ⟨steps + 1, .step branch path live step⟩

open Classical in
private noncomputable def greatest (admissible : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 => if admissible (n + 1) then n + 1 else greatest admissible n

private theorem greatest_le (admissible : Nat → Prop) (cap : Nat) : greatest admissible cap ≤ cap := by
  classical
  induction cap with
  | zero => exact Nat.le_refl 0
  | succ cap ih => by_cases yes : admissible (cap + 1) <;> simp [greatest, yes] <;> omega

private theorem le_greatest (admissible : Nat → Prop) (cap k : Nat) (within : k ≤ cap)
    (legal : admissible k) : k ≤ greatest admissible cap := by
  classical
  induction cap with
  | zero => exact within
  | succ cap ih =>
    by_cases top : admissible (cap + 1)
    · simpa [greatest, top] using within
    · have earlier : k ≤ cap := by
        by_cases same : k = cap + 1
        · exact False.elim (top (same ▸ legal))
        · omega
      simpa [greatest, top] using ih earlier

private theorem greatest_admissible (admissible : Nat → Prop) (cap : Nat)
    (existsOne : ∃ k, k ≤ cap ∧ admissible k) : admissible (greatest admissible cap) := by
  classical
  induction cap with
  | zero =>
    obtain ⟨k, within, legal⟩ := existsOne
    have zero : k = 0 := by omega
    subst k
    exact legal
  | succ cap ih =>
    by_cases top : admissible (cap + 1)
    · simp [greatest, top]
    · obtain ⟨k, within, legal⟩ := existsOne
      have earlier : k ≤ cap := by
        by_cases same : k = cap + 1
        · exact False.elim (top (same ▸ legal))
        · omega
      simpa [greatest, top] using ih ⟨k, earlier, legal⟩

/-- A common bound on the number of steps along all paths from this input
yields a decreasing rank on the reachable configurations. -/
noncomputable def terminating_of_boundedPaths (P : Program states symbols) (initial : Config width states symbols)
    (cap : Nat) (bounded : ∀ steps c, ReachableIn P initial steps c → steps ≤ cap) : Terminating P initial where
  rank c := cap - greatest (fun k => ReachableIn P initial k c) cap
  decreases {c d} branch reachable live step := by
    let fromRoot (c : Config width states symbols) (k : Nat) := ReachableIn P initial k c
    obtain ⟨k, starts⟩ := reachable_length reachable
    have longest : fromRoot c (greatest (fromRoot c) cap) :=
      greatest_admissible _ _ ⟨k, bounded k c starts, starts⟩
    have extended : fromRoot d (greatest (fromRoot c) cap + 1) := .step branch longest live step
    have strictly := le_greatest (fromRoot d) cap _ (bounded _ d extended) extended
    have below := greatest_le (fromRoot d) cap
    change cap - greatest (fromRoot d) cap < cap - greatest (fromRoot c) cap
    omega

/-- The vocabulary separates bit addresses, configuration classes, and machine labels. -/
inductive Name (width states symbols : Nat) where
  | address (bit : Fin width)
  | row (level : Fin 4) (side : Bool)
  | initial
  | head
  | state (q : Fin states)
  | symbol (a : Fin symbols)
  deriving DecidableEq

abbrev signatureSize (width states symbols : Nat) : Nat := width + 10 + states + symbols

private def Name.number : Name width states symbols → Nat
  | .address i => i.val
  | .row level side => width + 2 * level.val + side.toNat
  | .initial => width + 8
  | .head => width + 9
  | .state q => width + 10 + q.val
  | .symbol a => width + 10 + states + a.val

def Name.index (name : Name width states symbols) : Fin (signatureSize width states symbols) :=
  ⟨name.number, by
    unfold signatureSize
    cases name with
    | row level side => have h := level.isLt; cases side <;> simp [Name.number] <;> omega
    | address i | state i | symbol i => have h := i.isLt; simp [Name.number] <;> omega
    | initial | head => simp [Name.number]; omega⟩

theorem Name.index_injective {a b : Name width states symbols} (same : a.index = b.index) : a = b := by
  have val := congrArg Fin.val same
  change a.number = b.number at val
  cases a <;> cases b <;> simp only [Name.number] at val
  all_goals first
    | rfl
    | exact False.elim (by omega)
    | congr 1; apply Fin.ext; omega
    | cases ‹Bool› <;> (try cases ‹Bool›) <;> simp only [Bool.toNat_true, Bool.toNat_false] at val <;>
        first | exact False.elim (by omega) | congr 1; apply Fin.ext; omega

abbrev Vocab (width states symbols : Nat) := Fin (signatureSize width states symbols)

abbrev rowTag (width states symbols : Nat) (level : Fin 4) (side : Bool) : Vocab width states symbols :=
  Name.index (.row level side)

abbrev headTag (width states symbols : Nat) : Vocab width states symbols := Name.index .head
abbrev initialTag (width states symbols : Nat) : Vocab width states symbols := Name.index .initial
abbrev stateTag (width symbols : Nat) (q : Fin states) : Vocab width states symbols := Name.index (.state q)
abbrev symbolTag (width states : Nat) (a : Fin symbols) : Vocab width states symbols := Name.index (.symbol a)

def addressTags (width states symbols : Nat) : List (Vocab width states symbols) :=
  (List.finRange width).map fun i => Name.index (.address i)

abbrev Row (width states symbols : Nat) (M : Model (signatureSize width states symbols)) (label : Vocab width states symbols) :=
  Addresses.Row M label (addressTags width states symbols)

private theorem addressTags_length (width states symbols : Nat) : (addressTags width states symbols).length = width := by
  simp [addressTags]

def Row.at (row : Row width states symbols M label) (i : Fin (2 ^ width)) : M.Domain :=
  row.cell (i.cast (congrArg (2 ^ ·) (addressTags_length width states symbols).symm))

private theorem Row.description (row : Row width states symbols M label) (i : Fin (2 ^ width)) :
    M.unary label (row.at i) ∧ Addresses.position M (row.at i) (addressTags width states symbols) = i.val :=
  row.describe _

private theorem Row.order (row : Row width states symbols M label) {i j : Fin (2 ^ width)} (ij : i.val < j.val) :
    M.T (row.at i) (row.at j) := row.ordered ij

def noSecondHead (label head : Fin n) : Guarded n :=
  .neg (.pair (.and (.atom label .x) (.and (.atom label .y) (.and (.atom head .x) (.atom head .y)))))

private theorem noSecondHead_holds (M : Model n) (e : Assignment M.Domain) (label head : Fin n) :
    Holds M e (noSecondHead label head) ↔
      ∀ a b, M.T a b → M.unary label a → M.unary label b → M.unary head a → ¬ M.unary head b := by
  classical
  simp [noSecondHead, Holds, assignPair]

private theorem Row.head_eq (row : Row width states symbols M label) (e : Assignment M.Domain)
    (unique : Holds M e (noSecondHead label (headTag width states symbols))) {i j : Fin (2 ^ width)}
    (hi : M.unary (headTag width states symbols) (row.at i)) (hj : M.unary (headTag width states symbols) (row.at j)) : i = j := by
  have h := (noSecondHead_holds M e _ _).mp unique
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · exact False.elim (h _ _ (row.order lt) (row.description i).1 (row.description j).1 hi hj)
  · exact eq
  · exact False.elim (h _ _ (row.order gt) (row.description j).1 (row.description i).1 hj hi)

structure Represents (row : Row width states symbols M label) (c : Config width states symbols) : Prop where
  tape : ∀ i, M.unary (symbolTag width states (c.tape i)) (row.at i)
  head : M.unary (headTag width states symbols) (row.at c.head)
  state : M.unary (stateTag width symbols c.state) (row.at c.head)

def Action.label (action : Action states symbols) (width : Nat) : Addresses.Transition (signatureSize width states symbols) :=
  ⟨symbolTag width states action.write, stateTag width symbols action.next, action.direction⟩

def copyRule (width states symbols : Nat) (forward : Bool) (parent child : Vocab width states symbols) (a : Fin symbols) :=
  Addresses.copyUnscanned forward parent child (headTag width states symbols) (symbolTag width states a) (addressTags width states symbols)

def localRule (width : Nat) (forward : Bool) (parent child : Vocab width states symbols)
    (state : Fin states) (symbol : Fin symbols) (actions : List (Action states symbols)) :=
  Addresses.transitionRule forward parent child (headTag width states symbols) (stateTag width symbols state)
    (symbolTag width states symbol) (addressTags width states symbols) (actions.map (Action.label · width))

/-- Read a legal successor from a row connected to the current configuration.
The known old symbols determine the whole new tape, including unscanned cells. -/
theorem extract_step (M : Model (signatureSize width states symbols)) (e : Assignment M.Domain)
    (forward : Bool) {parent child : Vocab width states symbols} (row : Row width states symbols M parent)
    (next : Row width states symbols M child) (c : Config width states symbols) (configuration : Represents row c)
    (actions : List (Action states symbols)) (connected : ∀ i j, edge M.T forward (row.cell i) (next.cell j))
    (unique : Holds M e (noSecondHead parent (headTag width states symbols)))
    (copy : ∀ a, Holds M e (copyRule width states symbols forward parent child a))
    (rule : Holds M e (localRule width forward parent child c.state (c.tape c.head) actions)) :
    ∃ action ∈ actions, ∃ d, Step c action d ∧ Represents next d := by
  let index := c.head.cast (congrArg (2 ^ ·) (addressTags_length width states symbols).symm)
  obtain ⟨selected, member, j, moved, written, head, state⟩ := Addresses.transitionRule_row M e forward
    (headTag width states symbols) (stateTag width symbols c.state) (symbolTag width states (c.tape c.head))
    (addressTags width states symbols) _ row next connected rule index configuration.head configuration.state (configuration.tape c.head)
  obtain ⟨action, present, rfl⟩ := List.mem_map.mp member
  let nextHead := j.cast (congrArg (2 ^ ·) (addressTags_length width states symbols))
  let d := c.after action nextHead
  refine ⟨action, present, d, ⟨moved, rfl⟩, ?_, ?_, ?_⟩
  · intro i
    by_cases scanned : i = c.head
    · subst i
      simpa [d, Config.after, Action.label, Row.at, index] using written
    · have noHead : ¬ M.unary (headTag width states symbols) (row.at i) := fun h =>
        scanned (row.head_eq e unique h configuration.head)
      have kept := Addresses.copyUnscanned_row M e forward (headTag width states symbols) (symbolTag width states (c.tape i))
        (addressTags width states symbols) row next (copy (c.tape i)) connected
        (i.cast (congrArg (2 ^ ·) (addressTags_length width states symbols).symm)) noHead
      simp [d, Config.after, scanned, Row.at]
      exact kept.mp (configuration.tape i)
  · simpa [d, Config.after, nextHead, Row.at] using head
  · simpa [d, Config.after, nextHead, Row.at, Action.label] using state

def nextLevel (level : Fin 4) : Fin 4 := ⟨(level.val + 1) % 4, Nat.mod_lt _ (by decide)⟩

def forwards (level : Fin 4) : Bool := decide (level.val % 2 = 0)

private theorem nextLevel_turns (level : Fin 4) : (!forwards (nextLevel level)) = forwards level := by
  unfold forwards
  change (!decide ((level.val + 1) % 4 % 2 = 0)) = decide (level.val % 2 = 0)
  have even_or_odd := Nat.mod_lt level.val (by decide : 0 < 2)
  by_cases even : level.val % 2 = 0
  · simp [even] <;> omega
  · simp [even] <;> omega

def chosenActions (P : Program states symbols) (q : Fin states) (a : Fin symbols) (side : Bool) :
    Option (List (Action states symbols)) :=
  match P.kind q with
  | .existential => if side then none else some [P.transition q a false, P.transition q a true]
  | .universal => some [P.transition q a side]
  | .accept | .reject => none

def always : Guarded n := .neg .falsum

def conjunction : List (Guarded n) → Guarded n
  | [] => always
  | p :: ps => .and p (conjunction ps)

private theorem conjunction_holds (M : Model n) (e : Assignment M.Domain) (ps : List (Guarded n)) :
    Holds M e (conjunction ps) ↔ ∀ p ∈ ps, Holds M e p := by
  induction ps with
  | nil => simp [conjunction, always, Holds]
  | cons p ps ih => simp [conjunction, Holds, ih, List.mem_cons, or_imp, forall_and]

def eachFin (count : Nat) (rule : Fin count → Guarded n) : Guarded n := conjunction ((List.finRange count).map rule)

private theorem eachFin_holds (M : Model n) (e : Assignment M.Domain) (count : Nat) (rule : Fin count → Guarded n) :
    Holds M e (eachFin count rule) ↔ ∀ i, Holds M e (rule i) := by
  simp [eachFin, conjunction_holds]

def both (rule : Bool → Guarded n) : Guarded n := .and (rule false) (rule true)

private theorem both_holds (M : Model n) (e : Assignment M.Domain) (rule : Bool → Guarded n) :
    Holds M e (both rule) ↔ ∀ side, Holds M e (rule side) := by
  constructor
  · rintro ⟨a, b⟩ side
    cases side
    · exact a
    · exact b
  · exact fun h => ⟨h false, h true⟩

def requireClass (initial root : Fin n) : Guarded n :=
  .neg (.some .x (.and (.atom initial .x) (.neg (.atom root .x))))

private theorem requireClass_holds (M : Model n) (e : Assignment M.Domain) (initial root : Fin n) :
    Holds M e (requireClass initial root) ↔ ∀ a, M.unary initial a → M.unary root a := by
  classical
  simp [requireClass, Holds]

def avoidReject (P : Program states symbols) (width : Nat) (q : Fin states) : Guarded (signatureSize width states symbols) :=
  if P.kind q = .reject then .neg (.some .x (.atom (stateTag width symbols q) .x)) else always

private theorem avoidReject_holds (M : Model (signatureSize width states symbols)) (e : Assignment M.Domain)
    (P : Program states symbols) (q : Fin states) : Holds M e (avoidReject P width q) ↔
      P.kind q = .reject → ∀ a, ¬ M.unary (stateTag width symbols q) a := by
  by_cases bad : P.kind q = .reject <;> simp [avoidReject, bad, always, Holds]

def actionRule (P : Program states symbols) (width : Nat) (forward : Bool)
    (parent child : Vocab width states symbols) (side : Bool) (q : Fin states) (a : Fin symbols) :=
  match chosenActions P q a side with
  | none => always
  | some actions => localRule width forward parent child q a actions

private theorem actionRule_holds (M : Model (signatureSize width states symbols)) (e : Assignment M.Domain)
    (P : Program states symbols) (forward : Bool) (parent child : Vocab width states symbols) (side : Bool) (q : Fin states)
    (a : Fin symbols) : Holds M e (actionRule P width forward parent child side q a) ↔
      ∀ actions, chosenActions P q a side = some actions → Holds M e (localRule width forward parent child q a actions) := by
  cases h : chosenActions P q a side <;> simp [actionRule, h, always, Holds]

private def initialRule (P : Program states symbols) (width : Nat) (w : Word) : Guarded (signatureSize width states symbols) :=
  Addresses.initialConfiguration (initialTag width states symbols) (headTag width states symbols)
    (stateTag width symbols P.start) (symbolTag width states P.blank) (symbolTag width states ∘ P.inputSymbol)
    (addressTags width states symbols) w

def walkRule (width states symbols : Nat) (level : Fin 4) (side : Bool) :=
  Addresses.rowWalk (!forwards level) (rowTag width states symbols level side) (addressTags width states symbols)

def linkRule (width states symbols : Nat) (level : Fin 4) (side : Bool) :=
  Addresses.childLinks (forwards level) (rowTag width states symbols level side)
    (rowTag width states symbols (nextLevel level) false) (rowTag width states symbols (nextLevel level) true)
    (addressTags width states symbols)

def classRules (P : Program states symbols) (width : Nat) (level : Fin 4) (side : Bool) : Guarded (signatureSize width states symbols) :=
  let parent := rowTag width states symbols level side
  .and (walkRule width states symbols level side) (.and (linkRule width states symbols level side)
    (.and (noSecondHead parent (headTag width states symbols))
      (both fun childSide =>
        let child := rowTag width states symbols (nextLevel level) childSide
        .and (eachFin symbols (copyRule width states symbols (forwards level) parent child))
          (eachFin states fun q => eachFin symbols (actionRule P width (forwards level) parent child childSide q)))))

def computationRules (P : Program states symbols) (width : Nat) :
    Guarded (signatureSize width states symbols) :=
  .and (requireClass (initialTag width states symbols) (rowTag width states symbols 0 false))
    (.and (eachFin states (avoidReject P width)) (eachFin 4 fun level => both (classRules P width level)))

/-- One formula for the bounded input configuration, both branch classes,
head uniqueness, local updates, and the exclusion of rejecting states. -/
def formula (P : Program states symbols) (width : Nat) (w : Word) : Guarded (signatureSize width states symbols) :=
  .and (initialRule P width w) (computationRules P width)

private structure Laws (M : Model (signatureSize width states symbols)) (e : Assignment M.Domain)
    (P : Program states symbols) (w : Word) : Prop where
  initial : Holds M e (initialRule P width w)
  rootClass : ∀ a, M.unary (initialTag width states symbols) a → M.unary (rowTag width states symbols 0 false) a
  noReject : ∀ q, P.kind q = .reject → ∀ a, ¬ M.unary (stateTag width symbols q) a
  walk : ∀ level side, Holds M e (walkRule width states symbols level side)
  link : ∀ level side, Holds M e (linkRule width states symbols level side)
  oneHead : ∀ level side, Holds M e (noSecondHead (rowTag width states symbols level side) (headTag width states symbols))
  copy : ∀ level side child a, Holds M e (copyRule width states symbols (forwards level) (rowTag width states symbols level side)
    (rowTag width states symbols (nextLevel level) child) a)
  action : ∀ level side child q a actions, chosenActions P q a child = some actions →
    Holds M e (localRule width (forwards level) (rowTag width states symbols level side)
      (rowTag width states symbols (nextLevel level) child) q a actions)

private theorem formula_holds (M : Model (signatureSize width states symbols)) (e : Assignment M.Domain) (P : Program states symbols)
    (w : Word) : Holds M e (formula P width w) ↔ Laws M e P w := by
  simp only [formula, computationRules, Holds, requireClass_holds, eachFin_holds, avoidReject_holds, both_holds, classRules,
    actionRule_holds]
  constructor
  · rintro ⟨initial, root, reject, classes⟩
    exact ⟨initial, root, reject, fun l s => (classes l s).1, fun l s => (classes l s).2.1,
      fun l s => (classes l s).2.2.1, fun l s c => ((classes l s).2.2.2 c).1,
      fun l s c => ((classes l s).2.2.2 c).2⟩
  · intro laws
    exact ⟨laws.initial, laws.rootClass, laws.noReject, fun l s => ⟨laws.walk l s, laws.link l s, laws.oneHead l s,
      fun c => ⟨laws.copy l s c, laws.action l s c⟩⟩⟩

private theorem row_children (M : Model (signatureSize width states symbols)) (e : Assignment M.Domain)
    (P : Program states symbols) (w : Word) (laws : Laws M e P w) (level : Fin 4) (side : Bool)
    (row : Row width states symbols M (rowTag width states symbols level side)) :
    ∃ left : Row width states symbols M (rowTag width states symbols (nextLevel level) false),
      ∃ right : Row width states symbols M (rowTag width states symbols (nextLevel level) true),
      (∀ i j, edge M.T (forwards level) (row.cell i) (left.cell j)) ∧
        ∀ i j, edge M.T (forwards level) (row.cell i) (right.cell j) := by
  have walk (s : Bool) : Holds M e (Addresses.rowWalk (forwards level) (rowTag width states symbols (nextLevel level) s)
      (addressTags width states symbols)) := by
    have h := laws.walk (nextLevel level) s
    unfold walkRule at h
    rw [nextLevel_turns] at h
    exact h
  obtain ⟨left, right, links⟩ := Addresses.extract_children M e (forwards level) _ _ _ _ row (laws.link level side)
    (walk false) (walk true)
  exact ⟨left, right, fun i j => (links i j).1, fun i j => (links i j).2⟩

private theorem represented_accepts (M : Model (signatureSize width states symbols)) (e : Assignment M.Domain)
    (P : Program states symbols) (w : Word) (laws : Laws M e P w) (finite : Terminating P (P.initial width w))
    (c : Config width states symbols) (level : Fin 4) (side : Bool)
    (row : Row width states symbols M (rowTag width states symbols level side))
    (reachable : Reachable P (P.initial width w) c) (represented : Represents row c) : Accepts P c := by
  suffices run : ∀ (k : Nat) (c : Config width states symbols) (level : Fin 4) (side : Bool)
      (row : Row width states symbols M (rowTag width states symbols level side)),
      finite.rank c = k → Reachable P (P.initial width w) c → Represents row c → Accepts P c from
    run _ c level side row rfl reachable represented
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro c level side row measure reached repr
    obtain ⟨left, right, connected₀, connected₁⟩ := row_children M e P w laws level side row
    cases mode : P.kind c.state with
    | accept => exact .accept mode
    | reject => exact False.elim (laws.noReject c.state mode _ repr.state)
    | existential =>
      have allowed : chosenActions P c.state (c.tape c.head) false = some [P.action c false, P.action c true] := by
        simp [chosenActions, mode, Program.action]
      obtain ⟨action, member, child, step, next⟩ := extract_step M e (forwards level) row left c repr _ connected₀
        (laws.oneHead level side) (laws.copy level side false) (laws.action level side false _ _ _ allowed)
      have option : action = P.action c false ∨ action = P.action c true := by simpa using member
      rcases option with rfl | rfl
      · have smaller := finite.decreases false reached (Or.inl mode) step
        exact .existential false mode step (ih _ (by omega) child (nextLevel level) false left rfl
          (.step false reached (Or.inl mode) step) next)
      · have smaller := finite.decreases true reached (Or.inl mode) step
        exact .existential true mode step (ih _ (by omega) child (nextLevel level) false left rfl
          (.step true reached (Or.inl mode) step) next)
    | universal =>
      have allowed (b : Bool) : chosenActions P c.state (c.tape c.head) b = some [P.action c b] := by
        simp [chosenActions, mode, Program.action]
      obtain ⟨action₀, is₀, child₀, step₀, next₀⟩ := extract_step M e (forwards level) row left c repr _ connected₀
        (laws.oneHead level side) (laws.copy level side false) (laws.action level side false _ _ _ (allowed false))
      obtain ⟨action₁, is₁, child₁, step₁, next₁⟩ := extract_step M e (forwards level) row right c repr _ connected₁
        (laws.oneHead level side) (laws.copy level side true) (laws.action level side true _ _ _ (allowed true))
      have eq₀ : action₀ = P.action c false := List.mem_singleton.mp is₀
      have eq₁ : action₁ = P.action c true := List.mem_singleton.mp is₁
      rw [eq₀] at step₀
      rw [eq₁] at step₁
      have small₀ := finite.decreases false reached (Or.inr mode) step₀
      have small₁ := finite.decreases true reached (Or.inr mode) step₁
      exact .universal mode step₀ (ih _ (by omega) child₀ (nextLevel level) false left rfl
        (.step false reached (Or.inr mode) step₀) next₀) step₁ (ih _ (by omega) child₁ (nextLevel level) true right rfl
        (.step true reached (Or.inr mode) step₁) next₁)

private theorem extract_initial (M : Model (signatureSize width states symbols)) (e : Assignment M.Domain)
    (P : Program states symbols) (w : Word) (laws : Laws M e P w) :
    ∃ row : Row width states symbols M (rowTag width states symbols 0 false), Represents row (P.initial width w) := by
  obtain ⟨root, atHead, atState, input, padding⟩ := Addresses.initialConfiguration_extract M e
    (initialTag width states symbols) (headTag width states symbols) (stateTag width symbols P.start) (symbolTag width states P.blank)
    (symbolTag width states ∘ P.inputSymbol) (addressTags width states symbols) w laws.initial
  let row : Row width states symbols M (rowTag width states symbols 0 false) :=
    ⟨root.cell, fun i => ⟨laws.rootClass _ (root.describe i).1, (root.describe i).2⟩, root.ordered⟩
  refine ⟨row, ?_, atHead, atState⟩
  intro i
  let j := i.cast (congrArg (2 ^ ·) (addressTags_length width states symbols).symm)
  cases read : w[i.val]? with
  | none =>
    have past : w.length ≤ i.val := List.getElem?_eq_none_iff.mp read
    simpa [Program.initial, read, Row.at, row, j] using padding j past
  | some b =>
    simpa [Program.initial, read, Row.at, row, j] using input j b read

/-- For a terminating bounded machine, every model of the compiled formula
contains an accepting computation. -/
theorem accepts_of_satisfiable (P : Program states symbols) (width : Nat) (w : Word) (finite : Terminating P (P.initial width w))
    (sat : Satisfiable (formula P width w)) : Accepts P (P.initial width w) := by
  obtain ⟨M, all⟩ := sat
  haveI : Nonempty M.Domain := M.nonempty
  classical
  let e : Assignment M.Domain := fun _ => Classical.choice ‹Nonempty M.Domain›
  have laws := (formula_holds M e P w).mp (all e)
  obtain ⟨root, represented⟩ := extract_initial M e P w laws
  exact represented_accepts M e P w laws finite _ 0 false root .initial represented

private inductive RowData (width states symbols : Nat) where
  | live (c : Config width states symbols)
  | idle (tape : Fin (2 ^ width) → Fin symbols)

private def RowData.tape : RowData width states symbols → Fin (2 ^ width) → Fin symbols
  | .live c => c.tape
  | .idle tape => tape

private def RowData.hasHead : RowData width states symbols → Fin (2 ^ width) → Prop
  | .live c, i => i = c.head
  | .idle _, _ => False

private def RowData.hasState : RowData width states symbols → Fin (2 ^ width) → Fin states → Prop
  | .live c, i, q => i = c.head ∧ q = c.state
  | .idle _, _, _ => False

private def RowData.accepted (P : Program states symbols) : RowData width states symbols → Prop
  | .live c => Accepts P c
  | .idle _ => True

private inductive Extension (P : Program states symbols) (side : Bool) :
    RowData width states symbols → RowData width states symbols → Prop where
  | idle (tape) : Extension P side (.idle tape) (.idle tape)
  | accepted {c} : P.kind c.state = .accept → Extension P side (.live c) (.idle c.tape)
  | ignored {c} : P.kind c.state = .existential → side = true → Extension P side (.live c) (.idle c.tape)
  | existential {c d} (branch : Bool) : P.kind c.state = .existential → side = false →
      Step c (P.action c branch) d → Extension P side (.live c) (.live d)
  | universal {c d} : P.kind c.state = .universal → Step c (P.action c side) d → Extension P side (.live c) (.live d)

private theorem extension_exists (P : Program states symbols) (source : RowData width states symbols)
    (safe : source.accepted P) (side : Bool) : ∃ child, child.accepted P ∧ Extension P side source child := by
  cases source with
  | idle tape => exact ⟨.idle tape, trivial, .idle tape⟩
  | live c =>
    change Accepts P c at safe
    cases safe with
    | accept mode => exact ⟨.idle c.tape, trivial, .accepted mode⟩
    | existential branch mode step next =>
      cases side with
      | false => exact ⟨.live _, next, .existential branch mode rfl step⟩
      | true => exact ⟨.idle c.tape, trivial, .ignored mode rfl⟩
    | universal mode step₀ next₀ step₁ next₁ =>
      cases side with
      | false => exact ⟨.live _, next₀, .universal mode step₀⟩
      | true => exact ⟨.live _, next₁, .universal mode step₁⟩

private theorem Extension.copy {P : Program states symbols} {side : Bool} {parent child : RowData width states symbols}
    (ok : Extension P side parent child) (i : Fin (2 ^ width)) (unscanned : ¬ parent.hasHead i) :
    parent.tape i = child.tape i := by
  cases ok with
  | idle | accepted | ignored => rfl
  | existential _ _ _ step | universal _ step =>
    simp only [RowData.hasHead] at unscanned
    have update := congrArg (fun c => c.tape i) step.2
    simp only [Config.after, ite_eq_right unscanned] at update
    exact update.symm

private theorem Extension.chosen {P : Program states symbols} {side : Bool} {parent child : RowData width states symbols}
    (ok : Extension P side parent child) (i : Fin (2 ^ width)) (q : Fin states) (a : Fin symbols)
    (state : parent.hasState i q) (read : parent.tape i = a) (actions : List (Action states symbols))
    (allowed : chosenActions P q a side = some actions) :
    ∃ action ∈ actions, ∃ d, child = .live d ∧
      Addresses.movesTo action.direction i.val d.head.val ∧ d.tape i = action.write ∧ d.state = action.next := by
  cases ok with
  | idle => exact False.elim state
  | accepted mode =>
    rw [state.2] at allowed
    simp [chosenActions, mode] at allowed
  | ignored mode right =>
    rw [state.2, right] at allowed
    simp [chosenActions, mode] at allowed
  | @existential c d branch mode left step =>
    have atHead : i = c.head := state.1
    have sameState : q = c.state := state.2
    subst i
    subst q
    change c.tape c.head = a at read
    subst a
    simp [chosenActions, mode, left] at allowed
    refine ⟨P.action c branch, ?_, d, rfl, step.1, ?_, ?_⟩
    · rw [← allowed]
      cases branch <;> simp [Program.action]
    · simpa [Config.after] using congrArg (fun c' => c'.tape c.head) step.2
    · exact congrArg Config.state step.2
  | @universal c d mode step =>
    have atHead : i = c.head := state.1
    have sameState : q = c.state := state.2
    subst i
    subst q
    change c.tape c.head = a at read
    subst a
    simp only [chosenActions, mode, Option.some.injEq] at allowed
    refine ⟨P.action c side, ?_, d, rfl, step.1, ?_, ?_⟩
    · rw [← allowed]
      simp [Program.action]
    · simpa [Config.after] using congrArg (fun c' => c'.tape c.head) step.2
    · exact congrArg Config.state step.2

private noncomputable def decorated (P : Program states symbols) (root : Config width states symbols) (ok : Accepts P root) :
    List Bool → {row : RowData width states symbols // row.accepted P}
  | [] => ⟨.live root, ok⟩
  | side :: path =>
    let parent := decorated P root ok path
    let witness := extension_exists P parent.val parent.property side
    ⟨Classical.choose witness, (Classical.choose_spec witness).1⟩

private theorem decorated_child (P : Program states symbols) (root : Config width states symbols) (ok : Accepts P root)
    (path : List Bool) (side : Bool) : Extension P side (decorated P root ok path).val (decorated P root ok (side :: path)).val :=
  (Classical.choose_spec (extension_exists P (decorated P root ok path).val (decorated P root ok path).property side)).2

private def pathLevel (path : List Bool) : Fin 4 := ⟨path.length % 4, Nat.mod_lt _ (by decide)⟩

private def pathSide (path : List Bool) : Bool := path.headD false

private theorem pathLevel_cons (p : List Bool) (side : Bool) : pathLevel (side :: p) = nextLevel (pathLevel p) := by
  apply Fin.ext
  change (p.length + 1) % 4 = (p.length % 4 + 1) % 4
  omega

private def nameHolds (data : List Bool → RowData width states symbols) (cell : ComputationTree.Cell width) :
    Name width states symbols → Prop
  | .address j => cell.address.val.testBit j.val = true
  | .row level side => pathLevel cell.path = level ∧ pathSide cell.path = side
  | .initial => cell.path = []
  | .head => (data cell.path).hasHead cell.address
  | .state q => (data cell.path).hasState cell.address q
  | .symbol a => (data cell.path).tape cell.address = a

private def treeModel (data : List Bool → RowData width states symbols) : Model.{0} (signatureSize width states symbols) :=
  ComputationTree.model width fun p cell => ∃ name, name.index = p ∧ nameHolds data cell name

private theorem treeModel_name (data : List Bool → RowData width states symbols) (cell : ComputationTree.Cell width)
    (name : Name width states symbols) : (treeModel data).unary name.index cell ↔ nameHolds data cell name := by
  constructor
  · rintro ⟨other, same, h⟩
    exact Name.index_injective same ▸ h
  · exact fun h => ⟨name, rfl, h⟩

private theorem position_of_bits (M : Model n) (x : M.Domain) (k a : Nat) (address : Fin k → Fin n)
    (bound : a < 2 ^ k) (bits : ∀ i, M.unary (address i) x ↔ a.testBit i.val = true) :
    Addresses.position M x ((List.finRange k).map address) = a := by
  induction k generalizing a with
  | zero =>
    change 0 = a
    change a < 1 at bound
    omega
  | succ k ih =>
    have small : a / 2 < 2 ^ k := by rw [Nat.pow_succ] at bound; omega
    have tail := ih (a / 2) (address ∘ Fin.succ) small (fun i => by simpa [Nat.testBit_div_two] using bits i.succ)
    have lowBit : Addresses.digit M (address 0) x = a % 2 := by
      classical
      have h := bits 0
      change M.unary (address 0) x ↔ a.testBit 0 = true at h
      rw [Nat.testBit_zero, decide_eq_true_eq] at h
      have bit := Nat.mod_lt a (by decide : 0 < 2)
      by_cases odd : a % 2 = 1 <;> simp [Addresses.digit, h, odd] <;> omega
    simp only [List.finRange_succ, List.map_cons, List.map_map, Addresses.position, tail, lowBit]
    omega

private theorem tree_position (data : List Bool → RowData width states symbols) (cell : ComputationTree.Cell width) :
    Addresses.position (treeModel data) cell (addressTags width states symbols) = cell.address.val :=
  position_of_bits (treeModel data) cell width cell.address.val (fun i => Name.index (.address i)) cell.address.isLt
    (fun i => treeModel_name data cell (.address i))

private theorem tree_row (data : List Bool → RowData width states symbols) (a : ComputationTree.Cell width)
    (level : Fin 4) (side : Bool) : (treeModel data).unary (rowTag width states symbols level side) a ↔
      pathLevel a.path = level ∧ pathSide a.path = side := treeModel_name data a (.row level side)

private theorem tree_initial (data : List Bool → RowData width states symbols) (a : ComputationTree.Cell width) :
    (treeModel data).unary (initialTag width states symbols) a ↔ a.path = [] := treeModel_name data a .initial

private theorem tree_head (data : List Bool → RowData width states symbols) (a : ComputationTree.Cell width) :
    (treeModel data).unary (headTag width states symbols) a ↔ (data a.path).hasHead a.address := treeModel_name data a .head

private theorem tree_state (data : List Bool → RowData width states symbols) (a : ComputationTree.Cell width) (q : Fin states) :
    (treeModel data).unary (stateTag width symbols q) a ↔ (data a.path).hasState a.address q := treeModel_name data a (.state q)

private theorem tree_symbol (data : List Bool → RowData width states symbols) (a : ComputationTree.Cell width) (s : Fin symbols) :
    (treeModel data).unary (symbolTag width states s) a ↔ (data a.path).tape a.address = s := treeModel_name data a (.symbol s)

private theorem tree_edge (data : List Bool → RowData width states symbols) {a b : ComputationTree.Cell width} {level : Fin 4}
    (source : pathLevel a.path = level) (target : pathLevel b.path = nextLevel level) :
    edge (treeModel data).T (forwards level) a b ↔ ComputationTree.Child a.path b.path := by
  have levelNext := congrArg Fin.val (target.trans (congrArg nextLevel source).symm)
  change b.path.length % 4 = (a.path.length % 4 + 1) % 4 at levelNext
  have next : b.path.length % 4 = (a.path.length + 1) % 4 := by omega
  have parity : forwards level = decide (a.path.length % 2 = 0) := by rw [← source]; simp [forwards, pathLevel]
  rw [parity]
  exact ComputationTree.guarded_next_class next

private theorem tree_same_row (data : List Bool → RowData width states symbols) {a b : ComputationTree.Cell width}
    (same : pathLevel a.path = pathLevel b.path) (rel : (treeModel data).T a b) : a.path = b.path :=
  (ComputationTree.before_same_class (congrArg Fin.val same) |>.mp rel).1

private theorem tree_initialRule (P : Program states symbols) (width : Nat) (w : Word)
    (data : List Bool → RowData width states symbols) (root : data [] = .live (P.initial width w))
    (e : Assignment (ComputationTree.Cell width)) : Holds (treeModel data) e (initialRule P width w) := by
  have highest : 2 ^ width - 1 < 2 ^ width := by have := Nat.two_pow_pos width; omega
  unfold initialRule Addresses.initialConfiguration
  constructor
  · apply (Addresses.initialSpine_holds (treeModel data) e (initialTag width states symbols) (addressTags width states symbols)).mpr
    let tip : ComputationTree.Cell width := ⟨[], ⟨2 ^ width - 1, highest⟩⟩
    refine ⟨⟨tip, (tree_initial data tip).mpr rfl, ?_⟩, ?_⟩
    · rw [tree_position data tip, addressTags_length]
    · intro a initial positive
      have first := (tree_initial data a).mp initial
      have nonzero : a.address.val ≠ 0 := fun h => positive ((tree_position data a).trans h)
      let b : ComputationTree.Cell width := ⟨[], ⟨a.address.val - 1, by have h := a.address.isLt; omega⟩⟩
      refine ⟨b, Or.inl ⟨first.symm, by change a.address.val - 1 < a.address.val; omega⟩,
        (tree_initial data b).mpr rfl, ?_⟩
      rw [tree_position data a, tree_position data b]
      change a.address.val = a.address.val - 1 + 1
      omega
  · apply (Addresses.initialTape_holds (treeModel data) e (initialTag width states symbols) (headTag width states symbols)
      (stateTag width symbols P.start) (symbolTag width states P.blank) (symbolTag width states ∘ P.inputSymbol)
      (addressTags width states symbols) w).mpr
    refine ⟨?_, ?_, ?_⟩
    · intro a initial zero
      have place := (tree_position data a).symm.trans zero
      refine ⟨(tree_head data a).mpr ?_, (tree_state data a P.start).mpr ?_⟩ <;>
        rw [(tree_initial data a).mp initial, root]
      · exact Fin.ext place
      · exact ⟨Fin.ext place, rfl⟩
    · intro i b read a initial index
      apply (tree_symbol data a (P.inputSymbol b)).mpr
      rw [(tree_initial data a).mp initial, root]
      simp [RowData.tape, Program.initial, (tree_position data a).symm.trans index, read]
    · intro a initial past
      apply (tree_symbol data a P.blank).mpr
      rw [(tree_initial data a).mp initial, root]
      rw [tree_position data a] at past
      have none : w[a.address.val]? = none := List.getElem?_eq_none_iff.mpr past
      simp [RowData.tape, Program.initial, none]

private theorem tree_walkRule (data : List Bool → RowData width states symbols) (e : Assignment (ComputationTree.Cell width))
    (level : Fin 4) (side : Bool) : Holds (treeModel data) e (walkRule width states symbols level side) := by
  apply (Addresses.rowWalk_holds (treeModel data) e (!forwards level) (rowTag width states symbols level side)
    (addressTags width states symbols)).mpr
  intro a tagged interior
  have tag := (tree_row data a level side).mp tagged
  have position := tree_position data a
  rw [position] at interior
  have bound := a.address.isLt
  cases turn : forwards level with
  | false =>
    have away : a.address.val ≠ 2 ^ width - 1 := by simpa [turn, Addresses.endAddress, addressTags_length] using interior
    let b : ComputationTree.Cell width := ⟨a.path, ⟨a.address.val + 1, by omega⟩⟩
    refine ⟨b, ?_, (tree_row data b level side).mpr tag, ?_⟩
    · exact Or.inl ⟨rfl, Nat.lt_succ_self _⟩
    · simp only [Bool.not_false, ite_true, tree_position data b, position]
      rfl
  | true =>
    have away : a.address.val ≠ 0 := by simpa [turn, Addresses.endAddress] using interior
    let b : ComputationTree.Cell width := ⟨a.path, ⟨a.address.val - 1, by omega⟩⟩
    refine ⟨b, ?_, (tree_row data b level side).mpr tag, ?_⟩
    · exact Or.inl ⟨rfl, by change a.address.val - 1 < a.address.val; omega⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, tree_position data b, position]
      change a.address.val = a.address.val - 1 + 1
      omega

private theorem tree_linkRule (data : List Bool → RowData width states symbols) (e : Assignment (ComputationTree.Cell width))
    (level : Fin 4) (side : Bool) : Holds (treeModel data) e (linkRule width states symbols level side) := by
  apply (Addresses.childLinks_holds (treeModel data) e (forwards level) _ _ _ _).mpr
  intro a tagged _
  have source := ((tree_row data a level side).mp tagged).1
  let pos := Addresses.endAddress (!forwards level) (addressTags width states symbols)
  have bound : pos < 2 ^ width := by
    have positive := Nat.two_pow_pos width
    unfold pos Addresses.endAddress
    rw [addressTags_length]
    split <;> omega
  have child (branch : Bool) : ∃ b, edge (treeModel data).T (forwards level) a b ∧
      (treeModel data).unary (rowTag width states symbols (nextLevel level) branch) b ∧
      Addresses.position (treeModel data) b (addressTags width states symbols) = pos := by
    let b : ComputationTree.Cell width := ⟨branch :: a.path, ⟨pos, bound⟩⟩
    have levelB : pathLevel b.path = nextLevel level := (pathLevel_cons a.path branch).trans (congrArg nextLevel source)
    exact ⟨b, (tree_edge data source levelB).mpr ⟨branch, rfl⟩,
      (tree_row data b (nextLevel level) branch).mpr ⟨levelB, rfl⟩, tree_position data b⟩
  exact ⟨child false, child true⟩

private theorem tree_oneHead (data : List Bool → RowData width states symbols) (e : Assignment (ComputationTree.Cell width))
    (level : Fin 4) (side : Bool) : Holds (treeModel data) e (noSecondHead (rowTag width states symbols level side) (headTag width states symbols)) := by
  apply (noSecondHead_holds (treeModel data) e _ _).mpr
  intro a b ordered labelA labelB headA headB
  have atA := (tree_head data a).mp headA
  have atB := (tree_head data b).mp headB
  have sameClass := ((tree_row data a level side).mp labelA).1.trans ((tree_row data b level side).mp labelB).1.symm
  obtain ⟨same, less⟩ := (ComputationTree.before_same_class (congrArg Fin.val sameClass)).mp ordered
  rw [same] at atA
  generalize result : data b.path = row at atA atB
  cases row with
  | idle => exact atA
  | live c =>
    change a.address = c.head at atA
    change b.address = c.head at atB
    rw [atA, atB] at less
    exact Nat.lt_irrefl _ less

private theorem tree_extension (P : Program states symbols) (data : List Bool → RowData width states symbols)
    (children : ∀ path side, Extension P side (data path) (data (side :: path)))
    {a b : ComputationTree.Cell width} (level : Fin 4) (side : Bool)
    (linked : edge (treeModel data).T (forwards level) a b) (parent : pathLevel a.path = level)
    (child : pathLevel b.path = nextLevel level ∧ pathSide b.path = side) : Extension P side (data a.path) (data b.path) := by
  obtain ⟨branch, path⟩ := (tree_edge data parent child.1).mp linked
  have same : branch = side := by simpa [pathSide, path] using child.2
  rw [path, same]
  exact children a.path side

private theorem tree_copyRule (P : Program states symbols) (data : List Bool → RowData width states symbols)
    (children : ∀ path side, Extension P side (data path) (data (side :: path)))
    (e : Assignment (ComputationTree.Cell width)) (level : Fin 4) (side childSide : Bool) (s : Fin symbols) :
    Holds (treeModel data) e (copyRule width states symbols (forwards level) (rowTag width states symbols level side)
      (rowTag width states symbols (nextLevel level) childSide) s) := by
  apply (Addresses.copyUnscanned_holds (treeModel data) e (forwards level) _ _ (headTag width states symbols)
    (symbolTag width states s) (addressTags width states symbols)).mpr
  intro a b linked taggedA taggedB unscanned equal
  have extension := tree_extension P data children level childSide linked
    ((tree_row data a level side).mp taggedA).1 ((tree_row data b (nextLevel level) childSide).mp taggedB)
  have same : a.address = b.address := Fin.ext ((tree_position data a).symm.trans (equal.trans (tree_position data b)))
  have sameSymbol := extension.copy a.address (fun h => unscanned ((tree_head data a).mpr h))
  change (treeModel data).unary (symbolTag width states s) a ↔ (treeModel data).unary (symbolTag width states s) b
  rw [tree_symbol data a s, tree_symbol data b s, ← same, sameSymbol]

private theorem tree_move (data : List Bool → RowData width states symbols) (e : Assignment (ComputationTree.Cell width))
    (v : FO2PO.Var) (level : Fin 4) (side : Bool) (dir : Direction) (b : ComputationTree.Cell width)
    (d : Config width states symbols) (atCell : e v = b) (label : pathLevel b.path = level) (live : data b.path = .live d)
    (step : Addresses.movesTo dir b.address.val d.head.val) :
    Holds (treeModel data) e (Addresses.moveHead dir (rowTag width states symbols level side)
      (headTag width states symbols) (stateTag width symbols d.state) v (addressTags width states symbols)) := by
  have marks (c : ComputationTree.Cell width) (path : c.path = b.path) (head : c.address = d.head) :
      (treeModel data).unary (headTag width states symbols) c ∧ (treeModel data).unary (stateTag width symbols d.state) c := by
    refine ⟨(tree_head data c).mpr ?_, (tree_state data c d.state).mpr ?_⟩ <;> rw [path, live]
    · exact head
    · exact ⟨head, rfl⟩
  apply (Addresses.moveHead_holds (treeModel data) e dir _ _ _ v _).mpr
  cases dir with
  | stay =>
    change (treeModel data).unary (headTag width states symbols) (e v) ∧
      (treeModel data).unary (stateTag width symbols d.state) (e v)
    rw [atCell]
    exact marks b rfl (Fin.ext step.symm)
  | left =>
    intro c edge tag adjacent
    have path := tree_same_row data (((tree_row data c level side).mp tag).1.trans label.symm) (atCell ▸ edge)
    rw [atCell, tree_position data b, tree_position data c] at adjacent
    change b.address.val = d.head.val + 1 at step
    exact marks c path (Fin.ext (by omega))
  | right =>
    intro c edge tag adjacent
    have path := tree_same_row data (label.trans ((tree_row data c level side).mp tag).1.symm) (atCell ▸ edge)
    rw [atCell, tree_position data b, tree_position data c] at adjacent
    change d.head.val = b.address.val + 1 at step
    exact marks c path.symm (Fin.ext (by omega))

private theorem tree_apply (data : List Bool → RowData width states symbols) (e : Assignment (ComputationTree.Cell width))
    (v : FO2PO.Var) (level : Fin 4) (side : Bool) (action : Action states symbols) (b : ComputationTree.Cell width)
    (d : Config width states symbols) (atCell : e v = b) (label : pathLevel b.path = level) (live : data b.path = .live d)
    (step : Addresses.movesTo action.direction b.address.val d.head.val) (written : d.tape b.address = action.write)
    (state : d.state = action.next) : Holds (treeModel data) e (Addresses.applyTransition (rowTag width states symbols level side)
      (headTag width states symbols) v (addressTags width states symbols) (action.label width)) := by
  simp only [Addresses.applyTransition, Action.label, Holds]
  refine ⟨?_, ?_, ?_⟩
  · rw [atCell]
    apply (tree_symbol data b action.write).mpr
    rw [live]
    exact written
  · have loc := tree_position data b
    have inside := d.head.isLt
    cases motion : action.direction with
    | left =>
      intro zero
      have atZero := (Addresses.equalTo_holds (treeModel data) e v (addressTags width states symbols) 0).mp zero
      rw [atCell, loc] at atZero
      have goes : b.address.val = d.head.val + 1 := by simpa [motion, Addresses.movesTo] using step
      omega
    | right =>
      intro top
      have atMax := (Addresses.equalTo_holds (treeModel data) e v (addressTags width states symbols)
        (2 ^ (addressTags width states symbols).length - 1)).mp top
      rw [atCell, loc, addressTags_length] at atMax
      have goes : d.head.val = b.address.val + 1 := by simpa [motion, Addresses.movesTo] using step
      omega
    | stay => exact not_false
  · rw [← state]
    exact tree_move data e v level side action.direction b d atCell label live step

private theorem tree_actionRule (P : Program states symbols) (data : List Bool → RowData width states symbols)
    (children : ∀ path side, Extension P side (data path) (data (side :: path))) (e : Assignment (ComputationTree.Cell width))
    (level : Fin 4) (side childSide : Bool) (q : Fin states) (s : Fin symbols) :
    Holds (treeModel data) e (actionRule P width (forwards level) (rowTag width states symbols level side)
      (rowTag width states symbols (nextLevel level) childSide) childSide q s) := by
  apply (actionRule_holds (treeModel data) e P (forwards level) _ _ childSide q s).mpr
  intro choices allowed
  apply (Addresses.transitionRule_holds (treeModel data) e (forwards level) _ _ (headTag width states symbols)
    (stateTag width symbols q) (symbolTag width states s) (addressTags width states symbols) _).mpr
  intro a b linked tagA tagB _ state input samePosition
  have labelB := (tree_row data b (nextLevel level) childSide).mp tagB
  have extension := tree_extension P data children level childSide linked ((tree_row data a level side).mp tagA).1 labelB
  obtain ⟨action, member, d, live, moved, wrote, control⟩ :=
    extension.chosen a.address q s ((tree_state data a q).mp state) ((tree_symbol data a s).mp input) choices allowed
  have same : a.address = b.address := Fin.ext ((tree_position data a).symm.trans (samePosition.trans (tree_position data b)))
  rw [same] at moved wrote
  let target := if forwards level then assignPair a b else assignPair b a
  let v : FO2PO.Var := if forwards level then .y else .x
  have atCell : target v = b := by cases turn : forwards level <;> simp [target, v, turn, assignPair]
  exact ⟨action.label width, List.mem_map.mpr ⟨action, member, rfl⟩,
    tree_apply data target v (nextLevel level) childSide action b d atCell labelB.1 live moved wrote control⟩

/-- An accepting computation gives a model on the full binary tree. Vacant
branches carry only tape symbols and never introduce an extra machine head. -/
theorem satisfiable_of_accepts (P : Program states symbols) (width : Nat) (w : Word)
    (accepts : Accepts P (P.initial width w)) : Satisfiable.{0} (formula P width w) := by
  let data (path : List Bool) := (decorated P (P.initial width w) accepts path).val
  have children := decorated_child P (P.initial width w) accepts
  refine ⟨treeModel data, ?_⟩
  intro e
  apply (formula_holds (treeModel data) e P w).mpr
  refine ⟨tree_initialRule P width w data rfl e, ?_, ?_, tree_walkRule data e, tree_linkRule data e, tree_oneHead data e,
    tree_copyRule P data children e, ?_⟩
  · intro a initial
    have root := (tree_initial data a).mp initial
    exact (tree_row data a 0 false).mpr (by rw [root]; exact ⟨rfl, rfl⟩)
  · intro q reject a tagged
    have atState := (tree_state data a q).mp tagged
    have safe : (data a.path).accepted P := (decorated P (P.initial width w) accepts a.path).property
    generalize h : data a.path = row at atState safe
    cases row with
    | idle => exact atState
    | live c =>
      change a.address = c.head ∧ q = c.state at atState
      change Accepts P c at safe
      rw [atState.2] at reject
      cases safe <;> simp_all
  · intro level side child q a actions chosen
    exact (actionRule_holds (treeModel data) e P (forwards level) _ _ child q a).mp
      (tree_actionRule P data children e level side child q a) actions chosen

/-- The complete guarded encoding for a terminating bounded alternating machine. -/
theorem satisfiable_iff_accepts (P : Program states symbols) (width : Nat) (w : Word)
    (finite : Terminating P (P.initial width w)) :
    Satisfiable.{0} (formula P width w) ↔ Accepts P (P.initial width w) :=
  ⟨accepts_of_satisfiable P width w finite, satisfiable_of_accepts P width w⟩

/-- The project encoding of the formula belongs to the guarded source language
exactly when the bounded computation accepts. -/
theorem encoded_iff_accepts (P : Program states symbols) (width : Nat) (w : Word)
    (finite : Terminating P (P.initial width w)) :
    Decoding.GuardedWord.language (Decoding.GuardedWord.encode _ (formula P width w)) ↔ Accepts P (P.initial width w) := by
  constructor
  · rintro ⟨n, p, encoding, sat⟩
    have same := Decoding.GuardedWord.decode_eq_some_iff.mpr encoding
    rw [Decoding.GuardedWord.decode_encode] at same
    cases Option.some.inj same
    exact (satisfiable_iff_accepts P width w finite).mp sat
  · intro accepted
    exact ⟨_, formula P width w, rfl, (satisfiable_iff_accepts P width w finite).mpr accepted⟩

private def familyBudget (count each : Nat) : Nat := (each + 1) * count + 2

private theorem conjunction_nodes (ps : List (Guarded n)) (bound : Nat) (size : ∀ p ∈ ps, nodes p ≤ bound) :
    nodes (conjunction ps) ≤ familyBudget ps.length bound := by
  induction ps with
  | nil => exact Nat.le_refl 2
  | cons p ps ih =>
    have cost := size p (List.mem_cons_self ..)
    have tail := ih (fun p hp => size p (List.mem_cons_of_mem _ hp))
    simp only [conjunction, nodes, List.length_cons, familyBudget, Nat.mul_add, Nat.mul_one] at tail ⊢
    omega

private theorem eachFin_nodes (count bound : Nat) (rule : Fin count → Guarded n) (size : ∀ i, nodes (rule i) ≤ bound) :
    nodes (eachFin count rule) ≤ familyBudget count bound := by
  unfold eachFin
  have h := conjunction_nodes ((List.finRange count).map rule) bound (fun p hp => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact size i)
  simpa using h

private def actionBudget (width : Nat) : Nat := (16 * (width + 1) ^ 2 + 3 * width + 20) * 2 + 13 * width + 17

private theorem actionRule_nodes (P : Program states symbols) (width : Nat) (forward : Bool)
    (parent child : Vocab width states symbols) (side : Bool) (q : Fin states) (a : Fin symbols) :
    nodes (actionRule P width forward parent child side q a) ≤ actionBudget width := by
  have count (actions : List (Action states symbols)) (selected : chosenActions P q a side = some actions) : actions.length ≤ 2 := by
    cases h : P.kind q <;> cases side <;> simp [chosenActions, h] at selected <;> rw [← selected] <;> simp
  cases select : chosenActions P q a side with
  | none => simp [actionRule, select, always, nodes, actionBudget]
  | some actions =>
    have work := Addresses.transitionRule_nodes forward parent child (headTag width states symbols) (stateTag width symbols q)
      (symbolTag width states a) (addressTags width states symbols) (actions.map (Action.label · width))
    simp only [List.length_map, addressTags_length] at work
    have grow := Nat.mul_le_mul_left (16 * (width + 1) ^ 2 + 3 * width + 20) (count actions select)
    unfold actionBudget
    simp only [actionRule, select, localRule]
    omega

private def classBudget (width states symbols : Nat) : Nat :=
  let walk := 16 * (width + 1) ^ 2 + 3 * width + 13
  let link := 9 * width + 19
  let copy := familyBudget symbols (13 * width + 26)
  let actions := familyBudget states (familyBudget symbols (actionBudget width))
  walk + link + 9 + 2 * (copy + actions + 1) + 4

private theorem classRules_nodes (P : Program states symbols) (width : Nat) (level : Fin 4) (side : Bool) :
    nodes (classRules P width level side) ≤ classBudget width states symbols := by
  let parent := rowTag width states symbols level side
  let child (s : Bool) := rowTag width states symbols (nextLevel level) s
  let ps := addressTags width states symbols
  have walk := Addresses.rowWalk_nodes (!forwards level) parent ps
  have link := Addresses.childLinks_nodes (forwards level) parent (child false) (child true) ps
  have copy (s : Bool) := eachFin_nodes symbols (13 * width + 26) (copyRule width states symbols (forwards level) parent (child s))
    (fun a => by
      have h := Addresses.copyUnscanned_nodes (forwards level) parent (child s) (headTag width states symbols) (symbolTag width states a) ps
      simp only [copyRule, ps, addressTags_length] at h ⊢
      exact h)
  have updates (s : Bool) := eachFin_nodes states (familyBudget symbols (actionBudget width))
    (fun q => eachFin symbols (actionRule P width (forwards level) parent (child s) s q))
    (fun q => eachFin_nodes symbols (actionBudget width) _ (actionRule_nodes P width (forwards level) parent (child s) s q))
  have left := Nat.add_le_add (copy false) (updates false)
  have right := Nat.add_le_add (copy true) (updates true)
  simp only [classRules, both, noSecondHead, nodes, classBudget]
  simp only [ps, parent, child, addressTags_length] at walk link left right
  unfold walkRule linkRule
  change _ ≤ _
  omega

def formulaBudget (width states symbols inputLength : Nat) : Nat :=
  40 * (width + 1) ^ 2 + ((3 * width + 10) * inputLength + 16 * (width + 1) ^ 2 + 3 * width + 22) +
    familyBudget states 3 + familyBudget 4 (2 * classBudget width states symbols + 1) + 10

theorem formula_nodes (P : Program states symbols) (width : Nat) (w : Word) :
    nodes (formula P width w) ≤ formulaBudget width states symbols w.length := by
  have spine := Addresses.initialSpine_nodes (initialTag width states symbols) (addressTags width states symbols)
  have tape := Addresses.initialTape_nodes (initialTag width states symbols) (headTag width states symbols)
    (stateTag width symbols P.start) (symbolTag width states P.blank) (symbolTag width states ∘ P.inputSymbol)
    (addressTags width states symbols) w
  have reject := eachFin_nodes states 3 (avoidReject P width) (fun q => by
    by_cases bad : P.kind q = .reject <;> simp [avoidReject, bad, always, nodes])
  have classes := eachFin_nodes 4 (2 * classBudget width states symbols + 1) (fun level => both (classRules P width level))
    (fun level => by
      have left := classRules_nodes P width level false
      have right := classRules_nodes P width level true
      simp only [both, nodes]
      omega)
  simp only [addressTags_length] at spine tape
  simp only [formula, computationRules, initialRule, Addresses.initialConfiguration, requireClass, nodes, formulaBudget]
  omega

theorem encoded_length_le (P : Program states symbols) (width : Nat) (w : Word) :
    (Decoding.GuardedWord.encode _ (formula P width w)).length ≤
      signatureSize width states symbols + 1 + (2 * signatureSize width states symbols + 9) * formulaBudget width states symbols w.length :=
  Nat.le_trans (Decoding.GuardedWord.encode_length_le (formula P width w))
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (formula_nodes P width w)) _)

private theorem encoded_budget_polynomial {width : Nat → Nat} (states symbols : Nat) (hw : Complexity.HasPolyBound width) :
    Complexity.HasPolyBound (fun n => signatureSize (width n) states symbols + 1 +
      (2 * signatureSize (width n) states symbols + 9) * formulaBudget (width n) states symbols n) := by
  unfold signatureSize formulaBudget classBudget familyBudget actionBudget
  repeat first
    | exact hw
    | exact Complexity.HasPolyBound.argument
    | apply Complexity.HasPolyBound.const
    | apply Complexity.HasPolyBound.add
    | apply Complexity.HasPolyBound.mul
    | apply Complexity.HasPolyBound.pow

theorem encoded_length_polynomial (P : Program states symbols) (width : Nat → Nat) (hw : Complexity.HasPolyBound width) :
    ∃ d, ∀ w, (Decoding.GuardedWord.encode _ (formula P (width w.length) w)).length ≤ Complexity.poly d w.length := by
  obtain ⟨d, bound⟩ := encoded_budget_polynomial states symbols hw
  exact ⟨d, fun w => Nat.le_trans (encoded_length_le P (width w.length) w) (bound w.length)⟩

def acceptanceLanguage (P : Program states symbols) (width : Nat → Nat) : Statements.Language :=
  fun w => Accepts P (P.initial (width w.length) w)

def encodeInstance (P : Program states symbols) (width : Nat → Nat) (w : Word) : Word :=
  Decoding.GuardedWord.encode _ (formula P (width w.length) w)

open FO2PO.Decoding.GuardedWord in
/-- The binary header and the configuration rules before the first input clause. -/
def instancePrefix (P : Program states symbols) (width : Nat) : Word :=
  let tags := addressTags width states symbols
  let label := initialTag width states symbols
  let conjunction := Operator.and.source
  List.replicate (signatureSize width states symbols) true ++ [false] ++
    conjunction ++ conjunction ++ encodeSyntax (Addresses.initialSpine label tags) ++
    conjunction ++ encodeSyntax (Addresses.initialHead label (headTag width states symbols)
      (stateTag width symbols P.start) tags) ++ conjunction

open FO2PO.Decoding.GuardedWord in
/-- The conjunct emitted for a single bit and its zero-based input address. -/
def inputChunk (P : Program states symbols) (width index : Nat) (b : Bool) : Word :=
  Operator.and.source ++ encodeSyntax (Addresses.initialInputCell (initialTag width states symbols)
    (symbolTag width states (P.inputSymbol b)) (addressTags width states symbols) index)

open FO2PO.Decoding.GuardedWord in
/-- After the input clauses, close the conjunction and emit the blank
region and the computation rules. Only the input length is needed here. -/
def instanceSuffix (P : Program states symbols) (width inputLength : Nat) : Word :=
  encodeSyntax (.neg .falsum : Guarded (signatureSize width states symbols)) ++
    encodeSyntax (Addresses.initialBlanks (initialTag width states symbols)
      (symbolTag width states P.blank) (addressTags width states symbols) inputLength) ++
    encodeSyntax (computationRules P width)

open FO2PO.Decoding.GuardedWord in
private theorem encode_input_fold {α : Type} (clause : α → Guarded n) (input : List α) :
    encodeSyntax (input.foldr (fun a rest => .and (clause a) rest) (.neg .falsum)) =
      input.flatMap (fun a => Operator.and.source ++ encodeSyntax (clause a)) ++
        encodeSyntax (.neg .falsum : Guarded n) := by
  induction input with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldr_cons, encodeSyntax, List.flatMap_cons, Operator.source, ih, List.append_assoc]

open FO2PO.Decoding.GuardedWord in
private theorem encode_conjunction (p q : Guarded n) :
    encodeSyntax (.and p q) = Operator.and.source ++ encodeSyntax p ++ encodeSyntax q := rfl

open FO2PO.Decoding.GuardedWord in
theorem encodeInstance_eq_chunks (P : Program states symbols) (width : Nat → Nat) (w : Word) :
    let bits := width w.length
    encodeInstance P width w =
      instancePrefix P bits ++ w.zipIdx.flatMap (fun entry => inputChunk P bits entry.2 entry.1) ++
        instanceSuffix P bits w.length := by
  simp only [encodeInstance, formula, initialRule, Addresses.initialConfiguration_eq_fold, encode,
    encode_conjunction, encode_input_fold, instancePrefix, inputChunk, instanceSuffix, Function.comp_apply,
    List.append_assoc, List.cons_append, List.nil_append]

open FO2PO.Decoding.GuardedWord in
theorem inputChunk_length_le (P : Program states symbols) (width index : Nat) (b : Bool) :
    (inputChunk P width index b).length ≤
      Operator.and.source.length + (2 * signatureSize width states symbols + 9) * (3 * width + 9) := by
  have size := Addresses.initialInputCell_nodes (initialTag width states symbols)
    (symbolTag width states (P.inputSymbol b)) (addressTags width states symbols) index
  rw [addressTags_length] at size
  simp only [inputChunk, List.length_append]
  exact Nat.add_le_add_left (Nat.le_trans (encodeSyntax_length_le _) (Nat.mul_le_mul_left _ size)) _

/-- A machine that writes the compiled formula within a polynomial budget
is a many-one reduction from the input machine's acceptance language. -/
theorem reduction_of_generator (P : Program states symbols) (width : Nat → Nat)
    (finite : ∀ w, Terminating P (P.initial (width w.length) w))
    (generator : ∃ (machine : Statements.Machine) (degree : Nat), ∀ w, ∃ answer out,
      machine.run (Complexity.poly degree w.length) w = some (answer, out) ∧ out.output = encodeInstance P width w) :
    Statements.PolyTimeManyOne (acceptanceLanguage P width) Decoding.GuardedWord.language := by
  obtain ⟨machine, degree, generates⟩ := generator
  refine ⟨machine, degree, fun w => ?_⟩
  obtain ⟨answer, out, run, exactWord⟩ := generates w
  refine ⟨answer, out, run, ?_⟩
  rw [exactWord]
  exact (encoded_iff_accepts P (width w.length) w (finite w)).symm

end FO2PO.Guarded.Alternation

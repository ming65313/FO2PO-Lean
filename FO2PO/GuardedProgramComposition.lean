import FO2PO.GuardedMachineSubroutine

/-! Finite control can be embedded without changing the bounded tape, and
deterministic prefixes can select either continuation by their return bit. -/
namespace FO2PO.Guarded.Alternation

open Subroutine
open FO2PO.Statements (AlphabetMachine AlphabetTape)

def Action.mapState (a : Action s symbols) (f : Fin s → Fin t) : Action t symbols :=
  ⟨a.write, f a.next, a.direction⟩

def Config.mapState (c : Config width s symbols) (f : Fin s → Fin t) : Config width t symbols :=
  ⟨c.tape, c.head, f c.state⟩

structure Embedding (P : Program s symbols) (Q : Program t symbols) (f : Fin s → Fin t) : Prop where
  kind : ∀ q, Q.kind (f q) = P.kind q
  transition : ∀ q a b, Q.transition (f q) a b = (P.transition q a b).mapState f

theorem Embedding.step {P : Program s symbols} {Q : Program t symbols} {f : Fin s → Fin t}
    (embedding : Embedding P Q f) {c d : Config width s symbols} {b : Bool}
    (move : Step c (P.action c b) d) :
    Step (c.mapState f) (Q.action (c.mapState f) b) (d.mapState f) := by
  have code := embedding.transition c.state (c.tape c.head) b
  change Step (c.mapState f) (Q.transition (f c.state) (c.tape c.head) b) (d.mapState f)
  rw [code]
  refine ⟨move.1, ?_⟩
  exact congrArg (·.mapState f) move.2

private theorem Embedding.step_before {P : Program s symbols} {Q : Program t symbols} {f : Fin s → Fin t}
    (embedding : Embedding P Q f) {c : Config width s symbols} {out : Config width t symbols} {b : Bool}
    (move : Step (c.mapState f) (Q.action (c.mapState f) b) out) :
    ∃ d, Step c (P.action c b) d ∧ d.mapState f = out := by
  have code := embedding.transition c.state (c.tape c.head) b
  change Step (c.mapState f) (Q.transition (f c.state) (c.tape c.head) b) out at move
  rw [code] at move
  let d := c.after (P.action c b) out.head
  exact ⟨d, ⟨move.1, rfl⟩, move.2.symm⟩

theorem Embedding.accepts_iff {P : Program s symbols} {Q : Program t symbols} {f : Fin s → Fin t}
    (embedding : Embedding P Q f) (c : Config width s symbols) :
    Accepts Q (c.mapState f) ↔ Accepts P c := by
  constructor
  · intro accepted
    have reflect {out : Config width t symbols} (proof : Accepts Q out) :
        ∀ d : Config width s symbols, out = d.mapState f → Accepts P d := by
      induction proof with
      | accept kind =>
        rintro d rfl
        exact .accept ((embedding.kind d.state).symm.trans kind)
      | existential b kind step _ ih =>
        rintro d rfl
        obtain ⟨next, taken, destination⟩ := embedding.step_before step
        exact .existential b ((embedding.kind d.state).symm.trans kind) taken (ih next destination.symm)
      | universal kind left _ right _ il ir =>
        rintro d rfl
        obtain ⟨l, lm, dl⟩ := embedding.step_before left
        obtain ⟨r, rm, dr⟩ := embedding.step_before right
        exact .universal ((embedding.kind d.state).symm.trans kind) lm (il l dl.symm) rm (ir r dr.symm)
    exact reflect accepted c rfl
  · intro accepted
    induction accepted with
    | accept kind => exact .accept ((embedding.kind _).trans kind)
    | existential b kind move _ ih => exact .existential b ((embedding.kind _).trans kind) (embedding.step move) ih
    | universal kind l _ r _ il ir => exact .universal ((embedding.kind _).trans kind) (embedding.step l) il (embedding.step r) ir

theorem Embedding.reflect_path {P : Program s symbols} {Q : Program t symbols} {f : Fin s → Fin t}
    (embedding : Embedding P Q f) {c : Config width s symbols} {out : Config width t symbols} {length : Nat}
    (path : ReachableIn Q (c.mapState f) length out) :
    ∃ d, ReachableIn P c length d ∧ d.mapState f = out := by
  induction path with
  | initial => exact ⟨c, .initial, rfl⟩
  | step b _ live step ih =>
    obtain ⟨predecessor, fromRoot, rfl⟩ := ih
    obtain ⟨next, move, result⟩ := embedding.step_before step
    change Q.kind (f predecessor.state) = .existential ∨ Q.kind (f predecessor.state) = .universal at live
    rw [embedding.kind] at live
    exact ⟨next, .step b fromRoot live move, result⟩

theorem Subroutine.Segment.mapState {P : Program s symbols} {Q : Program t symbols} {f : Fin s → Fin t}
    (embedding : Embedding P Q f) {n : Nat} {c d : Config width s symbols}
    (segment : Segment P n c d) :
    Segment Q n (c.mapState f) (d.mapState f) := by
  induction segment with
  | nil => exact .nil _
  | cons edge _ ih =>
    exact .cons ⟨(embedding.kind _).trans edge.kind, fun b => embedding.step (edge.step b)⟩ ih

def Program.sum (P : Program s symbols) (Q : Program t symbols) : Program (s + t) symbols where
  kind := Fin.addCases P.kind Q.kind
  transition q a b := Fin.addCases (fun i => (P.transition i a b).mapState (·.castAdd t))
    (fun i => (Q.transition i a b).mapState (·.natAdd s)) q
  start := P.start.castAdd t
  blank := P.blank
  inputSymbol := P.inputSymbol

theorem Program.sum_left (P : Program s symbols) (Q : Program t symbols) :
    Embedding P (P.sum Q) (·.castAdd t) where
  kind q := by simp only [Program.sum, Fin.addCases_left]
  transition q a b := by simp only [Program.sum, Fin.addCases_left]

theorem Program.sum_right (P : Program s symbols) (Q : Program t symbols) :
    Embedding Q (P.sum Q) (·.natAdd s) where
  kind q := by simp only [Program.sum, Fin.addCases_right]
  transition q a b := by simp only [Program.sum, Fin.addCases_right]

def Program.withPrefix (P : Program s (k + 1)) (M : AlphabetMachine k) (resume : Bool → Fin s) :
    Program (M.states + s) (k + 1) :=
  let combined := install M s P.kind (fun q a b => (P.transition q a b).mapState (·.natAdd M.states))
    P.start resume P.inputSymbol
  { combined with start := M.start.castAdd s, blank := P.blank }

def Program.prefixInstalled (P : Program s (k + 1)) (M : AlphabetMachine k) (resume : Bool → Fin s) :
    Installed M (P.withPrefix M resume) where
  entry q := q.castAdd s
  leave b := (resume b).natAdd M.states
  kind q := by simp only [Program.withPrefix, install, Fin.addCases_left]
  transition q a b := by simp only [Program.withPrefix, install, Fin.addCases_left]

theorem Program.prefix_tail (P : Program s (k + 1)) (M : AlphabetMachine k) (resume : Bool → Fin s) :
    Embedding P (P.withPrefix M resume) (·.natAdd M.states) where
  kind q := by simp only [Program.withPrefix, install, Fin.addCases_right]
  transition q a b := by simp only [Program.withPrefix, install, Fin.addCases_right]

theorem Subroutine.config_mapState (t : AlphabetTape k) (fit : span t = 2 ^ width) (q : Fin s)
    (f : Fin s → Fin n) : (config t fit q).mapState f = config t fit (f q) := rfl

theorem Subroutine.terminal_accepts {P : Program s symbols} {c : Config width s symbols} {answer : Bool}
    (halted : P.kind c.state = if answer then .accept else .reject) :
    Accepts P c ↔ answer = true := by
  cases answer with
  | true => exact ⟨fun _ => rfl, fun _ => .accept halted⟩
  | false =>
    refine ⟨?_, fun impossible => nomatch impossible⟩
    intro h
    change P.kind c.state = .reject at halted
    cases h with
    | accept code => rw [halted] at code; cases code
    | existential _ code _ _ => rw [halted] at code; cases code
    | universal code _ _ _ _ => rw [halted] at code; cases code

theorem Subroutine.Segment.correct {P : Program s symbols} {len} {c d : Config width s symbols}
    (path : Segment P len c d) {result : Bool}
    (halted : P.kind d.state = if result then .accept else .reject) :
    (Accepts P c ↔ result = true) ∧
      ∀ length next, ReachableIn P c length next → length ≤ len := by
  refine ⟨path.accepts_iff.trans (terminal_accepts halted), fun _ _ reachable => ?_⟩
  apply path.bounds_paths _ reachable
  rw [halted]
  cases result <;> decide

end FO2PO.Guarded.Alternation

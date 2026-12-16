import FO2PO.GuardedTableauMachine

/-! Connect an initializer on the raw input tape to the verified tableau
program. Only termination and the final seed layout are required from
the initializer. The simulation and its space bound are supplied here. -/
namespace FO2PO.Guarded.Alternation.TableauMachine

open FO2PO.Statements
open Subroutine TableauFrame

def rawTape (width : Nat) (input : Word) : AlphabetTape 4 :=
  AlphabetTape.pointRight [] (TableauRegisterTape.cells input ++ List.replicate (2 ^ width - input.length) 0)

private theorem raw_contents (width : Nat) (input : Word) (fit : input.length ≤ 2 ^ width) :
    contents (rawTape width input) =
      TableauRegisterTape.cells input ++ List.replicate (2 ^ width - input.length) 0 := by
  let written := TableauRegisterTape.cells input ++ List.replicate (2 ^ width - input.length) 0
  have length : written.length = 2 ^ width := by
    simp only [written, TableauRegisterTape.cells, List.length_append, List.length_map, List.length_replicate]
    omega
  change contents (AlphabetTape.pointRight [] written) = written
  cases shape : written with
  | nil =>
    have positive := Nat.two_pow_pos width
    rw [shape] at length
    simp only [List.length_nil] at length
    omega
  | cons a rest => rfl

theorem raw_span (width : Nat) (input : Word) (fit : input.length ≤ 2 ^ width) :
    span (rawTape width input) = 2 ^ width := by
  rw [span, raw_contents width input fit]
  simp only [TableauRegisterTape.cells, List.length_append, List.length_map, List.length_replicate]
  omega

theorem raw_initial (P : Program states 5) (width : Nat) (input : Word)
    (fit : input.length ≤ 2 ^ width) (blank : P.blank = 0)
    (inputSymbol : P.inputSymbol = TableauRegisterTape.bitCell) :
    config (rawTape width input) (raw_span width input fit) P.start = P.initial width input := by
  simp only [config, Program.initial, Config.mk.injEq, and_true]
  refine ⟨?_, rfl⟩
  funext i
  change (contents (rawTape width input)).getD i.val 0 = (input[i.val]?).elim P.blank P.inputSymbol
  rw [raw_contents width input fit, blank, inputSymbol, List.getD_eq_getElem?_getD]
  by_cases inside : i.val < input.length
  · rw [List.getElem?_append_left (by simpa [TableauRegisterTape.cells] using inside)]
    simp only [TableauRegisterTape.cells, List.getElem?_map]
    cases input[i.val]? <;> rfl
  · have absent : input[i.val]? = none := List.getElem?_eq_none (by omega)
    rw [List.getElem?_append_right (by simpa [TableauRegisterTape.cells] using Nat.le_of_not_gt inside),
      List.getElem?_replicate, absent]
    split <;> rfl

def Initializes (degree : Nat) (initializer : AlphabetMachine 4) : Prop :=
  ∀ input : Word, ∃ fuel answer,
    initializer.runFrom fuel initializer.start (rawTape (Complexity.poly (degree + 3) input.length) input) =
      some (answer, (seed degree input).atAddress)

def fromRaw (M : Machine) (initializer : AlphabetMachine 4) : Program (initializer.states + States M.states) 5 :=
  (program M).withPrefix initializer (fun _ => (program M).start)

theorem initialized_correct (M : Machine) (degree : Nat) (initializer : AlphabetMachine 4)
    (initializes : Initializes degree initializer) (input : Word) :
    let p := fromRaw M initializer
    let initial := p.initial (Complexity.poly (degree + 3) input.length) input
    (Accepts p initial ↔ AlternatingTableau.acceptsAt M input (Complexity.double degree input.length)) ∧
      Nonempty (Terminating p initial) := by
  let width := Complexity.poly (degree + 3) input.length
  let exponent := Complexity.single degree input.length
  let f := seed degree input
  let fits := seed_size degree input
  let q := program M
  let p := fromRaw M initializer
  let c := atPhase M f fits .seek
  let initial := p.initial width input
  let embedded := q.prefix_tail initializer (fun _ => q.start)
  have length : input.length ≤ 2 ^ width := by
    have cap := frame_capacity degree input.length
    change 2 * exponent + input.length + 11 ≤ 2 ^ width at cap
    omega
  obtain ⟨fuel, answer, ran⟩ := initializes input
  obtain ⟨steps, _, boot⟩ := run_segment initializer
    (q.prefixInstalled initializer (fun _ => q.start))
    (raw_span width input length) (f.address_span.trans fits) ran
  have initialized : Segment p steps initial (c.mapState (·.natAdd initializer.states)) := by
    rw [show initial = config (rawTape width input) (raw_span width input length) p.start from
      (raw_initial p width input length rfl rfl).symm]
    exact boot
  have verified := seed_correct M degree input
  refine ⟨initialized.accepts_iff.trans ((embedded.accepts_iff c).trans verified.1), ?_⟩
  let start := AlternatingTableau.Binary.start M.states (2 ^ exponent)
  have rep : TableauFrame.Represents f exponent start := seed_represents degree input M.states
  have paths := (prepared_correct M f fits exponent rep (AlternatingTableau.Binary.start_inRange _ _)).2
  let cap := stepBudget exponent input.length * (AlternatingTableau.Binary.rank (2 ^ exponent) start + 1)
  refine ⟨terminating_of_boundedPaths p initial (steps + cap) (fun count out path => ?_)⟩
  by_cases short : count ≤ steps
  · omega
  obtain ⟨endConfig, run, _⟩ := embedded.reflect_path (initialized.after_return path (by omega))
  have bound : count - steps ≤ cap := paths _ endConfig run
  omega

end FO2PO.Guarded.Alternation.TableauMachine

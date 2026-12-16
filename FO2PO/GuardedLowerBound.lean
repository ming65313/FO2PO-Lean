import FO2PO.AlternatingTableau
import FO2PO.GuardedAlternation
import FO2PO.GuardedOutputWord
import FO2PO.GuardedTableauMultiplyFuel

/-! Assemble the lower bound from the two machine implementations. The address
width is an explicit polynomial, so the formula generator receives executable
width data rather than a mere growth bound. -/
namespace FO2PO.Guarded.LowerBound

open Statements

def TableauSimulation : Prop :=
  ∀ (machine : Machine) (degree : Nat),
    ∃ (states symbols : Nat) (program : Alternation.Program states symbols) (widthDegree : Nat),
      (∀ w, Nonempty (Alternation.Terminating program (program.initial (Complexity.poly widthDegree w.length) w))) ∧
      ∀ w, AlternatingTableau.acceptsAt machine w (Complexity.double degree w.length) ↔
        Alternation.Accepts program (program.initial (Complexity.poly widthDegree w.length) w)

def FormulaGeneration : Prop :=
  ∀ {states symbols : Nat} (program : Alternation.Program states symbols) (widthDegree : Nat),
    ∃ (machine : Machine) (degree : Nat), ∀ w, ∃ answer out,
      machine.run (Complexity.poly degree w.length) w = some (answer, out) ∧
      out.output = Alternation.encodeInstance program (Complexity.poly widthDegree) w

theorem tableauSimulation_of_initializer
    (build : ∀ degree, ∃ I : AlphabetMachine 4, Alternation.TableauMachine.Initializes degree I) :
    TableauSimulation := by
  intro machine degree
  obtain ⟨I, compiles⟩ := build degree
  refine ⟨_, 5, Alternation.TableauMachine.fromRaw machine I, degree + 3, ?_, ?_⟩
  · intro w
    exact (Alternation.TableauMachine.initialized_correct machine degree I compiles w).2
  · intro w
    exact (Alternation.TableauMachine.initialized_correct machine degree I compiles w).1.symm

theorem guardedHard_of_compilers (simulate : TableauSimulation) (generate : FormulaGeneration) :
    TwoEXPTIMEHard Decoding.GuardedWord.language := by
  intro language inTime
  obtain ⟨machine, degree, verifies⟩ := AlternatingTableau.twoEXPTIME_tableau inTime
  obtain ⟨states, symbols, program, widthDegree, terminating, correct⟩ := simulate machine degree
  obtain ⟨reducer, budget, work⟩ := Alternation.reduction_of_generator program (Complexity.poly widthDegree)
    (fun w => Classical.choice (terminating w)) (generate program widthDegree)
  refine ⟨reducer, budget, fun w => ?_⟩
  obtain ⟨answer, out, run, reduce⟩ := work w
  exact ⟨answer, out, run, (verifies w).trans ((correct w).trans reduce)⟩

theorem targetsHard_of_compilers (simulate : TableauSimulation) (generate : FormulaGeneration) :
    TwoEXPTIMEHard RawLanguage ∧ TwoEXPTIMEHard MonadicLanguage :=
  Decoding.GuardedWord.ArityValidation.hardness_of_guarded (guardedHard_of_compilers simulate generate)

theorem targetsHard_of_initializer
    (build : ∀ degree, ∃ I : AlphabetMachine 4, Alternation.TableauMachine.Initializes degree I)
    (generate : FormulaGeneration) :
    TwoEXPTIMEHard RawLanguage ∧ TwoEXPTIMEHard MonadicLanguage :=
  targetsHard_of_compilers (tableauSimulation_of_initializer build) generate

theorem targetsHard_of_allocator
    (allocate : ∀ degree, ∃ I : AlphabetMachine 4, Alternation.TableauMachine.Allocates degree I)
    (generate : FormulaGeneration) :
    TwoEXPTIMEHard RawLanguage ∧ TwoEXPTIMEHard MonadicLanguage := by
  apply targetsHard_of_initializer _ generate
  intro degree
  obtain ⟨I, layout⟩ := allocate degree
  exact ⟨_, Alternation.TableauMachine.initializes_of_allocator degree I layout⟩

theorem targetsHard_of_count_writer
    (count : ∀ degree, ∃ W : AlphabetMachine 4, Alternation.TableauMachine.WritesWorkCount degree W)
    (generate : FormulaGeneration) :
    TwoEXPTIMEHard RawLanguage ∧ TwoEXPTIMEHard MonadicLanguage := by
  apply targetsHard_of_allocator _ generate
  intro degree
  obtain ⟨W, writes⟩ := count degree
  exact ⟨_, Alternation.TableauMachine.allocates_of_count_writer degree W writes⟩

theorem targetsHard_of_polynomial_fuel_writer
    (fuel : ∀ degree, ∃ W : AlphabetMachine 4, Alternation.TableauMachine.WritesPolynomialFuel degree W)
    (generate : FormulaGeneration) :
    TwoEXPTIMEHard RawLanguage ∧ TwoEXPTIMEHard MonadicLanguage := by
  apply targetsHard_of_count_writer _ generate
  intro degree
  obtain ⟨W, writes⟩ := fuel degree
  exact ⟨_, Alternation.TableauMachine.writes_count_of_polynomial_fuel degree W writes⟩

theorem targetsHard_of_fuel_multiplier
    (multiplier : AlphabetMachine 4) (multiplies : Alternation.TableauMachine.MultipliesFuel multiplier)
    (generate : FormulaGeneration) :
    TwoEXPTIMEHard RawLanguage ∧ TwoEXPTIMEHard MonadicLanguage :=
  targetsHard_of_polynomial_fuel_writer
    (fun degree => ⟨_, Alternation.TableauMachine.polynomial_fuel_of_multiplier multiplier multiplies degree⟩) generate

theorem tableauSimulation : TableauSimulation := by
  apply tableauSimulation_of_initializer
  intro degree
  have fuel := Alternation.TableauMachine.writes_polynomial_fuel degree
  have count := Alternation.TableauMachine.writes_count_of_polynomial_fuel degree _ fuel
  have allocation := Alternation.TableauMachine.allocates_of_count_writer degree _ count
  exact ⟨_, Alternation.TableauMachine.initializes_of_allocator degree _ allocation⟩

theorem targetsHard_of_formula_generation (generate : FormulaGeneration) :
    TwoEXPTIMEHard RawLanguage ∧ TwoEXPTIMEHard MonadicLanguage :=
  targetsHard_of_compilers tableauSimulation generate

end FO2PO.Guarded.LowerBound

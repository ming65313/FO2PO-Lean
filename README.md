# FO2PO · Two-variable first-order logic with one strict partial order

This repository formalizes two results in Lean 4. General satisfiability for two-variable first-order logic with one distinguished strict partial order is **decidable** and **2-EXPTIME-hard**. The lower bound already holds when every other relation symbol is unary.

**The complexity upper bounds are still being formalized.** The remaining goals are a 2-EXPTIME upper bound for the original and monadic sentence encodings, and an EXPTIME upper bound for the explicit normal form.
## Contributors

Yingying Wei (魏莹莹) and Hanqing Sun (孙汉清) also contributed to the Lean 4 formalization.
## Scope

Formulas use two reusable variables, equality, one strict partial order, and a finite relational signature of arbitrary arities. A model has a nonempty domain. The distinguished relation is irreflexive and transitive. General satisfiability allows both finite and infinite models.

The normal form lists the available unary types and the constraints B1–B10 explicitly. It permits a type to require witnesses above, below, and incomparable with each of its elements. Each requirement can specify a list of alternative target types.

## Build and verify

Install [elan](https://github.com/leanprover/elan) and run the following commands from the repository root. The [toolchain file](lean-toolchain) pins Lean **4.36.0**. The proofs use Lean and its bundled standard library, with no external Lake packages.

```sh
lake build
lake env lean Verify.lean
```

The first command builds the library. The second prints the main statements and their axiom dependencies. [Verify.lean](Verify.lean) fails if any of the checked declarations depends on an axiom outside `propext`, `Classical.choice`, and `Quot.sound`. This also rejects proofs that depend on `sorryAx`.

## Main theorems

Start with [FO2PO.lean](FO2PO.lean). The following declarations can be inspected in any Lean file that imports the library.

```lean
import FO2PO

#check FO2PO.decidability
#check FO2PO.ProtectedBranchExtraction.input_correct
#check FO2PO.tests_correct
#check FO2PO.hardness
```

| Declaration in the `FO2PO` namespace | Result |
| --- | --- |
| `decidability` | Boolean solvers with correctness proofs exist for sentences and explicit normal forms. |
| `ProtectedBranchExtraction.input_correct` | For every input `i`, the concrete test `ProtectedBranchGeneration.inputTest i` returns true exactly when `Decision.Sat i` holds. |
| `tests_correct` | The three tests for encoded sentences, monadic sentences, and normal forms agree with their languages on every binary word, including malformed inputs. |
| `hardness` | Every language in 2-EXPTIME has polynomial-time many-one reductions to both `RawLanguage` and `MonadicLanguage`. |

[Syntax.lean](FO2PO/Syntax.lean) defines formulas and model semantics. [Decision.lean](FO2PO/Decision.lean) defines a solver. [Statements.lean](FO2PO/Statements.lean) fixes the binary encodings, deterministic machine model, time classes, and reduction notion. The correctness proofs for the encoded tests are in [Decoding.lean](FO2PO/Decoding.lean).

## Proof guide

### Decidability

1. [ScottNormalForm.lean](FO2PO/ScottNormalForm.lean) and [BinaryElim.lean](FO2PO/BinaryElim.lean) reduce sentences to finite families of [normal forms](FO2PO/NormalForm.lean). Three cyclic phases and witness indices separate requests that could otherwise impose incompatible relation values on one pair.
2. [Blocks.lean](FO2PO/Blocks.lean) and [BlockCompression.lean](FO2PO/BlockCompression.lean) group points by connected components of incomparability within each type. Ordinary blocks move comparison witnesses outside the block. Their internal templates are singletons or two-element antichains.
3. [CutOrbits.lean](FO2PO/CutOrbits.lean) describes the positions of free points by initial segments of the protected chains. [MixedOrbitPruning.lean](FO2PO/MixedOrbitPruning.lean) removes orbits with unmet witness requirements. [Reconstruction.lean](FO2PO/Reconstruction.lean) proves that the resulting relation is a strict partial order.
4. [TreeRegisters.lean](FO2PO/TreeRegisters.lean), [TreeExtrema.lean](FO2PO/TreeExtrema.lean), and [BuchiTree.lean](FO2PO/BuchiTree.lean) reduce the remaining existence question to Büchi tree automaton emptiness. The theorem `TreeExtrema.realize_certificate` constructs an assignment with exact subtree extrema while preserving the required local comparisons.
5. [ProtectedBranchGeneration.lean](FO2PO/ProtectedBranchGeneration.lean) enumerates and checks the finite branches. [ProtectedBranchExtraction.lean](FO2PO/ProtectedBranchExtraction.lean) extracts an accepting branch from a satisfying model and assembles the decision procedure.

### Lower bound

[AlternatingTableau.lean](FO2PO/AlternatingTableau.lean) and [GuardedAlternation.lean](FO2PO/GuardedAlternation.lean) connect bounded computations to satisfiability with a transitive guard. [Guarded.lean](FO2PO/Guarded.lean) translates guarded formulas to the strict partial order language using an extra unary predicate to encode the diagonal. [GuardedLowerBound.lean](FO2PO/GuardedLowerBound.lean) and [GuardedFormulaAssembly.lean](FO2PO/GuardedFormulaAssembly.lean) establish the reductions, including the polynomial-time generation of their outputs.

## Related literature

- Dariusz Marzec and Lidia Tendera. [On two-variable first-order logic with a partial order](https://doi.org/10.1093/logcom/exaf068). *Journal of Logic and Computation*, 2026.
- Szymon Toruńczyk and Thomas Zeume. [Register Automata with Extrema Constraints, and an Application to Two-Variable Logic](https://lmcs.episciences.org/9246/pdf). *Logical Methods in Computer Science*, 2022.
- Emanuel Kieroński. [On the complexity of the two-variable guarded fragment with transitive guards](https://doi.org/10.1016/j.ic.2006.08.001). *Information and Computation*, 2006.

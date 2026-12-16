import FO2PO.Complexity
import FO2PO.Decision

namespace FO2PO.Statements

abbrev Word := List Bool

inductive Symbol where
  | blank | zero | one
  deriving DecidableEq, Repr

def Symbol.ofBit : Bool → Symbol
  | false => .zero
  | true => .one

inductive Direction where
  | left | right | stay
  deriving DecidableEq, Repr

structure Tape where
  left : List Symbol
  head : Symbol
  right : List Symbol
  deriving Repr

namespace Tape

def readSide (xs : List Symbol) : Symbol × List Symbol :=
  match xs with
  | [] => (.blank, [])
  | s :: ss => (s, ss)

def input (w : Word) : Tape :=
  let (head, right) := readSide (w.map Symbol.ofBit)
  ⟨[], head, right⟩

def move (t : Tape) (s : Symbol) : Direction → Tape
  | .left =>
    let (head, rest) := readSide t.left
    ⟨rest, head, s :: t.right⟩
  | .right =>
    let (head, rest) := readSide t.right
    ⟨s :: t.left, head, rest⟩
  | .stay => ⟨t.left, s, t.right⟩

def readBits : List Symbol → Word
  | .zero :: rest => false :: readBits rest
  | .one :: rest => true :: readBits rest
  | _ => []

/-- At a reduction halt the output starts at the head and ends at the first blank. -/
def output (t : Tape) : Word := readBits (t.head :: t.right)

end Tape

inductive Action (q : Nat) where
  | halt (answer : Bool)
  | step (state : Fin q) (write : Symbol) (direction : Direction)

structure Machine where
  states : Nat
  start : Fin states
  transition : Fin states → Symbol → Action states

namespace Machine

def runFrom (M : Machine) : Nat → Fin M.states → Tape → Option (Bool × Tape)
  | 0, _, _ => none
  | fuel + 1, state, tape =>
    match M.transition state tape.head with
    | .halt a => some (a, tape)
    | .step q s d => M.runFrom fuel q (tape.move s d)

def run (M : Machine) (fuel : Nat) (word : Word) : Option (Bool × Tape) :=
  M.runFrom fuel M.start (Tape.input word)

end Machine

abbrev Language := Word → Prop

def DTime (bound : Nat → Nat) (L : Language) : Prop :=
  ∃ M : Machine, ∀ w, ∃ a t, M.run (bound w.length) w = some (a, t) ∧ (a = true ↔ L w)

def EXPTIME (L : Language) : Prop := ∃ d, DTime (Complexity.single d) L

def TwoEXPTIME (L : Language) : Prop := ∃ d, DTime (Complexity.double d) L

def PolyTimeManyOne (A B : Language) : Prop :=
  ∃ M : Machine, ∃ d, ∀ w, ∃ a t,
    M.run (Complexity.poly d w.length) w = some (a, t) ∧ (A w ↔ B t.output)

def TwoEXPTIMEHard (L : Language) : Prop :=
  ∀ K : Language, TwoEXPTIME K → PolyTimeManyOne K L

def TwoEXPTIMEComplete (L : Language) : Prop := TwoEXPTIME L ∧ TwoEXPTIMEHard L

def encodeNat (n : Nat) : Word :=
  let bits := (List.range (n.log2 + 1)).map (fun k => n.testBit (n.log2 - k))
  List.replicate bits.length true ++ [false] ++ bits

def encodeList (f : α → Word) (xs : List α) : Word :=
  encodeNat xs.length ++ xs.flatMap f

def encodeVar : Var → Word
  | .x => [false]
  | .y => [true]

def encodeFormula : Formula σ → Word
  | .falsum => encodeNat 0
  | .eq a b => encodeNat 1 ++ encodeVar a ++ encodeVar b
  | .lt a b => encodeNat 2 ++ encodeVar a ++ encodeVar b
  | .rel r args =>
    encodeNat 3 ++ encodeNat r.val ++ (List.finRange (σ.get r)).flatMap (fun i => encodeVar (args i))
  | .neg p => encodeNat 4 ++ encodeFormula p
  | .and p q => encodeNat 5 ++ encodeFormula p ++ encodeFormula q
  | .ex v p => encodeNat 6 ++ encodeVar v ++ encodeFormula p

def encodeInput (i : Decision.Input) : Word :=
  encodeList encodeNat i.1 ++ encodeFormula i.2.1

def encodeClause (c : NormalForm.Clause k) : Word :=
  let one := fun t (a : Fin k) => encodeNat t ++ encodeNat a.val
  let two := fun t (a b : Fin k) => one t a ++ encodeNat b.val
  let targets := encodeList (fun (a : Fin k) => encodeNat a.val)
  match c with
  | .b1 a => one 0 a
  | .b2a a => one 1 a
  | .b2b a b => two 2 a b
  | .b3 a b => two 3 a b
  | .b4 a b => two 4 a b
  | .b5a a => one 5 a
  | .b5b a b => two 6 a b
  | .b6 a xs => one 7 a ++ targets xs
  | .b7 a xs => one 8 a ++ targets xs
  | .b8 a xs => one 9 a ++ targets xs
  | .b9 xs => encodeNat 10 ++ targets xs
  | .b10 xs => encodeNat 11 ++ targets xs

/-- Unary count of available colors, so the length is measured on an
explicit list of complete types even when some colors occur in no clause. -/
def encodeNormal (i : NormalForm.Input) : Word :=
  List.replicate i.colors true ++ [false] ++ encodeList encodeClause i.clauses

def RawLanguage (w : Word) : Prop := ∃ i, encodeInput i = w ∧ Decision.Sat i

def MonadicLanguage (w : Word) : Prop :=
  ∃ i, encodeInput i = w ∧ (∀ a ∈ i.1, a = 1) ∧ Decision.Sat i

def NormalLanguage (w : Word) : Prop := ∃ i, encodeNormal i = w ∧ Decision.NormalSat i

end FO2PO.Statements

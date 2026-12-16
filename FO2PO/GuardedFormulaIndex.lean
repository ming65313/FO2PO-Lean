import FO2PO.AlphabetLift
import FO2PO.GuardedFormulaOutput
import FO2PO.GuardedHeaderCount
import FO2PO.GuardedAlternation

/-! The formula writer keeps a canonical binary predicate number. Appending
an address literal preserves the numeral, then advancing the numeral uses
only its reserved blanks. The output remains on the same tape. -/
namespace FO2PO.Decoding.GuardedWord.FormulaIndex

open FO2PO.Statements
open FO2PO.Guarded
open FormulaOutput

private abbrev R := @AlphabetTape.pointRight 7
private abbrev C := Cell 7
private abbrev bits (w : Word) : List C := w.map (AlphabetTape.binaryCell 5)
private abbrev larger : 6 ≤ 7 := by decide

/-- The predicate number is followed by a reserve and the output delimiter.
The head is at the beginning of its canonical numeral. -/
def indexTape (left : List (Cell 6)) (index gap : Nat) (out : Word)
    (padding : List (Cell 6)) : AlphabetTape 7 :=
  (tapeWithGap left (encodeNat index) gap out padding).lift larger

theorem indexTape_eq (left padding : List (Cell 6)) (index gap : Nat) (out : Word) :
    indexTape left index gap out padding =
      R (3 :: left.map (AlphabetTape.liftCell larger))
        (bits (encodeNat index) ++ (List.replicate gap 0 ++
          4 :: (bits out ++ padding.map (AlphabetTape.liftCell larger)))) := by
  have bitEq : AlphabetTape.liftCell larger ∘ AlphabetTape.binaryCell 4 = AlphabetTape.binaryCell 5 := by
    funext b
    cases b <;> exact Fin.ext rfl
  have layout : tapeWithGap left (encodeNat index) gap out padding =
      AlphabetTape.pointRight (3 :: left)
        ((encodeNat index).map (AlphabetTape.binaryCell 4) ++ List.replicate gap 0 ++
          4 :: (out.map (AlphabetTape.binaryCell 4) ++ padding)) := rfl
  rw [indexTape, layout, AlphabetTape.lift_pointRight]
  simp only [List.map_append, List.map_cons, List.map_map, bitEq, List.map_replicate, AlphabetTape.liftCell_zero,
    List.append_assoc]
  rfl

private def replaceLeft (value : C) : AlphabetMachine 7 where
  states := 3
  start := 0
  transition q a :=
    match q.val with
    | 0 => .step 1 a .left
    | 1 => .step 2 value .right
    | _ => .halt true

private theorem replace_left_run (left rest : List C) (old new : C) (index : Nat) :
    (replaceLeft new).runFrom 3 (replaceLeft new).start (R (old :: left) (bits (encodeNat index) ++ rest)) =
      some (true, R (new :: left) (bits (encodeNat index) ++ rest)) := by
  cases shape : encodeNat index with
  | nil =>
    have nonempty := EncodingBounds.encodeNat_length_ge index
    simp only [shape, List.length_nil] at nonempty
    omega
  | cons b more => rfl

private def openIndex : AlphabetMachine 7 :=
  (replaceLeft 0).link HeaderCount.increment (fun _ => some HeaderCount.increment.start)

def advanceIndex : AlphabetMachine 7 :=
  openIndex.link (replaceLeft 3) (fun _ => some (replaceLeft 3).start)

def advanceFuel (index : Nat) : Nat :=
  3 + HeaderCount.incrementFuel index + 3

theorem advance_index_run (left padding : List (Cell 6)) (index gap : Nat) (out : Word) (room : 2 ≤ gap) :
    ∃ spare, spare ≤ gap ∧ gap ≤ spare + 2 ∧
      advanceIndex.runFrom (advanceFuel index) advanceIndex.start (indexTape left index gap out padding) =
        some (true, indexTape left (index + 1) spare out padding) := by
  let before := left.map (AlphabetTape.liftCell larger)
  let after := 4 :: (bits out ++ padding.map (AlphabetTape.liftCell larger))
  have opened := replace_left_run before (List.replicate gap 0 ++ after) 3 0 index
  obtain ⟨spare, space, smaller, inc⟩ := HeaderCount.increment_run index gap before after room
  have increased := (replaceLeft 0).link_continue HeaderCount.increment
    (fun _ => some HeaderCount.increment.start) opened rfl inc
  have closed := replace_left_run before (List.replicate spare 0 ++ after) 0 3 (index + 1)
  have done := openIndex.link_continue (replaceLeft 3) (fun _ => some (replaceLeft 3).start) increased rfl closed
  refine ⟨spare, smaller, space, ?_⟩
  rw [indexTape_eq, indexTape_eq]
  exact done

/-- Prefix of the next literal in the conjunction asserting an address.
The Boolean is the required value of that address bit. -/
def addressLiteralPrefix (digit : Bool) : Word :=
  Operator.and.source ++ (if digit then [] else Operator.neg.source)

/-- One conjunct of the little-endian address comparison. -/
def addressLiteral (p : Fin n) (v : Var) (digit : Bool) : Word :=
  addressLiteralPrefix digit ++ (Token.atom p v).source

private def writePrefix (digit : Bool) : AlphabetMachine 7 :=
  (appendLiteral (addressLiteralPrefix digit)).liftAlphabet larger

private def writeAtom (v : Var) : AlphabetMachine 7 :=
  (appendAtom v).liftAlphabet larger

private def writeAddressLiteral (v : Var) (digit : Bool) : AlphabetMachine 7 :=
  (writePrefix digit).link (writeAtom v) (fun _ => some (writeAtom v).start)

/-- Write a conjunct and advance the predicate counter on the same tape.
Only the variable and sign are fixed in this subroutine's control. -/
def emitAddressLiteral (v : Var) (digit : Bool) : AlphabetMachine 7 :=
  (writeAddressLiteral v digit).link advanceIndex (fun _ => some advanceIndex.start)

def addressLiteralFuel (index gap outputLength : Nat) (v : Var) (digit : Bool) : Nat :=
  let size := (encodeNat index).length
  let pre := (addressLiteralPrefix digit).length
  literalFuel (size + gap) outputLength pre + atomFuelWithGap size (outputLength + pre) gap v +
    advanceFuel index

theorem emit_address_literal_run (left padding : List (Cell 6)) (out : Word) (gap : Nat)
    (p : Fin n) (v : Var) (digit : Bool) (room : 2 ≤ gap) :
    let word := addressLiteral p v digit
    ∃ spare, spare ≤ gap ∧ gap ≤ spare + 2 ∧
      (emitAddressLiteral v digit).runFrom (addressLiteralFuel p.val gap out.length v digit)
        (emitAddressLiteral v digit).start (indexTape left p.val gap out (List.replicate word.length 0 ++ padding)) =
          some (true, indexTape left (p.val + 1) spare (out ++ word) padding) := by
  let tag := addressLiteralPrefix digit
  let atom := (Token.atom p v).source
  let field := encodeNat p.val
  let rest := List.replicate atom.length (0 : Cell 6) ++ padding
  have first := (appendLiteral tag).liftAlphabet_run larger (append_literal_with_gap_run left rest field out tag gap)
  have second := (appendAtom v).liftAlphabet_run larger (append_atom_with_gap_run left padding (out ++ tag) gap p v)
  have joined := (writePrefix digit).link_continue (writeAtom v) (fun _ => some (writeAtom v).start) first rfl second
  have wrote : (writeAddressLiteral v digit).runFrom
      (literalFuel (field.length + gap) out.length tag.length +
        atomFuelWithGap field.length (out ++ tag).length gap v)
      (writeAddressLiteral v digit).start (indexTape left p.val gap out (List.replicate tag.length 0 ++ rest)) =
        some (true, indexTape left p.val gap (out ++ tag ++ atom) padding) := joined
  obtain ⟨spare, smaller, consumed, next⟩ := advance_index_run left padding p.val gap (out ++ tag ++ atom) room
  have ran := (writeAddressLiteral v digit).link_continue advanceIndex (fun _ => some advanceIndex.start) wrote rfl next
  have reserve : List.replicate tag.length (0 : Cell 6) ++ rest =
      List.replicate (addressLiteral p v digit).length 0 ++ padding := by
    simp only [rest, ← List.append_assoc, List.replicate_append_replicate, addressLiteral, tag, atom, List.length_append]
  rw [reserve] at ran
  refine ⟨spare, smaller, consumed, ?_⟩
  simpa only [emitAddressLiteral, AlphabetMachine.link, addressLiteralFuel, List.length_append,
    tag, atom, field, addressLiteral, List.append_assoc] using ran

private theorem addressLiteral_eq (p : Fin n) (v : Var) (digit : Bool) :
    addressLiteral p v digit =
      Operator.and.source ++ encodeSyntax (if digit then .atom p v else .neg (.atom p v)) := by
  cases digit <;> simp [addressLiteral, addressLiteralPrefix, Operator.source, Token.source, encodeSyntax,
    List.append_assoc]

/-- Traverse the address predicates in order, consuming one little-endian
bit of the target address per token fragment. -/
def comparisonWord (v : Var) : List (Fin n) → Nat → Word
  | [], target => if target = 0 then encodeSyntax (.neg .falsum : Guarded n) else Operator.falsum.source
  | p :: rest, target => addressLiteral p v (decide (target % 2 = 1)) ++ comparisonWord v rest (target / 2)

theorem comparisonWord_eq (v : Var) (ps : List (Fin n)) (target : Nat) :
    comparisonWord v ps target = encodeSyntax (Addresses.equalTo v ps target) := by
  induction ps generalizing target with
  | nil =>
    by_cases zero : target = 0 <;> simp [comparisonWord, Addresses.equalTo, zero, Operator.source, encodeSyntax] <;> rfl
  | cons p rest ih =>
    by_cases even : target % 2 = 0
    · simp [comparisonWord, addressLiteral_eq, Addresses.equalTo, even, ih, Operator.source, encodeSyntax,
        List.append_assoc]
    · have odd : target % 2 = 1 := by have := Nat.mod_lt target (by decide : 0 < 2); omega
      simp [comparisonWord, addressLiteral_eq, Addresses.equalTo, odd, ih, Operator.source, encodeSyntax,
        List.append_assoc]

end FO2PO.Decoding.GuardedWord.FormulaIndex

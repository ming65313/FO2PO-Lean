import FO2PO.AlphabetControl
import FO2PO.GuardedHeader
import FO2PO.GuardedStreaming

/-! Scan consecutive guarded tokens on one tape. The last bit of an atom's
tag becomes the origin marker for the numeral scanner. Symbols 6 and 7
record the value of the final bit of every token. -/
namespace FO2PO.Decoding.GuardedWord

open Statements

private abbrev WorkCell := Cell 7
private abbrev Cursor := @AlphabetTape.pointRight 7
private abbrev bit := AlphabetTape.binaryCell 5
private abbrev cells (w : Word) : List WorkCell := w.map bit
private abbrev rejected : WorkCell := 4
def endBit (b : Bool) : WorkCell := if b then 7 else 6

private def markEnd (w : Word) : List WorkCell :=
  match w.reverse with
  | [] => []
  | b :: rest => endBit b :: cells rest

/-- Control states follow the trie of the eight canonical tags. States 11
and 12 read the one or two extra bits of a fixed operator. -/
private def nextTag : Nat → Bool → Option (Fin 16)
  | 0, true => some 1
  | 1, false => some 2
  | 1, true => some 3
  | 2, false => some 13
  | 2, true => some 14
  | 3, false => some 4
  | 3, true => some 5
  | 4, true => some 6
  | 5, false => some 7
  | 6, _ => some 13
  | 7, true => some 8
  | 8, false => some 9
  | 8, true => some 10
  | 9, _ => some 11
  | 10, false => some 12
  | 10, true => some 13
  | 11, _ => some 13
  | 12, _ => some 11
  | _, _ => none

private abbrev tags : AlphabetMachine 7 where
  states := 16
  start := 0
  transition q a :=
    if q.val = 14 then .halt true
    else if q.val = 13 || q.val = 15 || (q.val = 0 && a.val = 0) then .halt false
    else
      let next := if a = bit false then nextTag q.val false
        else if a = bit true then nextTag q.val true else none
      match next with
      | none => .step 15 rejected .stay
      | some r => .step r
          (if r.val = 14 then NumeralBoundary.origin else if r.val = 13 then endBit (a == bit true) else a) .right

private abbrev variableBit : AlphabetMachine 7 where
  states := 2
  start := 0
  transition q a :=
    if q.val = 1 then .halt true
    else if a = bit false || a = bit true then .step 1 (endBit (a == bit true)) .right else .halt false

private abbrev fixedEnd : AlphabetMachine 7 where
  states := 1
  start := 0
  transition _ a := .halt (a != rejected)

private def variableEntry (b : Bool) : Option (Fin variableBit.states) := if b then some variableBit.start else none
private def atomTail := NumeralBoundary.checkedLexer.link variableBit variableEntry
private def endings := atomTail.link fixedEnd fun _ => none
private def endingEntry (b : Bool) : Option (Fin endings.states) :=
  some (if b then atomTail.start.castAdd fixedEnd.states else fixedEnd.start.natAdd atomTail.states)

abbrev tokenBoundary : AlphabetMachine 7 := tags.link endings endingEntry

/-- The cells put to the left of the head after consuming one token, in tape order. -/
def Token.crossed : Token n → List WorkCell
  | .operator op => markEnd op.source
  | .atom p v => markEnd (encodeVar v) ++ cells (encodeNat p.val).reverse ++
      [NumeralBoundary.origin, bit false, bit true]

private theorem tags_operator (op : Operator) (left suffix : List WorkCell) :
    tags.runFrom 10 tags.start (Cursor left (cells op.source ++ suffix)) =
      some (false, Cursor (markEnd op.source ++ left) suffix) := by
  cases op with
  | some v | diagonal v => cases v <;> rfl
  | move v d => cases v <;> cases d <;> rfl
  | _ => rfl

private theorem tags_atom (p : Fin n) (v : Var) (left suffix : List WorkCell) :
    tags.runFrom 10 tags.start (Cursor left (cells (Token.atom p v).source ++ suffix)) =
      some (true, Cursor (NumeralBoundary.origin :: bit false :: bit true :: left)
        (cells (encodeNat p.val ++ encodeVar v) ++ suffix)) := by
  rfl

private theorem tags_atomStart (left rest : List WorkCell) :
    tags.runFrom 10 tags.start (Cursor left (cells (encodeNat 1) ++ rest)) =
      some (true, Cursor (NumeralBoundary.origin :: bit false :: bit true :: left) rest) := rfl

private theorem tokenBoundary_empty (left tail : List WorkCell) (blank : (Cursor [] tail).head = 0) :
    tokenBoundary.runFrom 11 tokenBoundary.start (Cursor left tail) = some (true, Cursor left tail) := by
  cases tail with
  | nil => rfl
  | cons a rest =>
    change a = 0 at blank
    subst a
    rfl

def tokenBoundaryFuel (size : Nat) : Nat := 12 + NumeralBoundary.fuel size

private theorem numeralFuel_mono {a b : Nat} (h : a ≤ b) : NumeralBoundary.fuel a ≤ NumeralBoundary.fuel b := by
  unfold NumeralBoundary.fuel
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul h (by omega)) (by omega)) 4

theorem tokenBoundary_framed_run (token : Token n) (left suffix : List WorkCell)
    (valid : (Cursor [] suffix).head ≠ rejected) :
    tokenBoundary.runFrom (tokenBoundaryFuel token.source.length) tokenBoundary.start
      (Cursor left (cells token.source ++ suffix)) =
      some (true, Cursor (token.crossed ++ left) suffix) := by
  cases token with
  | operator op =>
    let cursor := Cursor (markEnd op.source ++ left) suffix
    have finish : fixedEnd.runFrom 1 fixedEnd.start cursor = some (true, cursor) := by
      change some ((Cursor [] suffix).head != rejected, cursor) = _
      simp [valid]
    have route := (atomTail.link_right fixedEnd (fun _ => none) 1 fixedEnd.start cursor).trans finish
    have executed := tags.link_continue endings endingEntry (tags_operator op left suffix) rfl route
    have budget : 10 + 1 ≤ tokenBoundaryFuel (Token.operator op : Token n).source.length := by
      unfold tokenBoundaryFuel
      omega
    obtain ⟨more, larger⟩ := Nat.exists_eq_add_of_le budget
    rw [larger]
    exact tokenBoundary.runFrom_add executed more
  | atom p v =>
    let before := bit false :: bit true :: left
    let after := cells (encodeNat p.val).reverse ++ NumeralBoundary.origin :: before
    let cursor := Cursor after (cells (encodeVar v) ++ suffix)
    have read : NumeralBoundary.checkedLexer.runFrom (NumeralBoundary.checkedFuel (EncodedSuccessor.payload p.val).length)
        NumeralBoundary.checkedLexer.start (Cursor (NumeralBoundary.origin :: before)
          (cells (encodeNat p.val ++ encodeVar v) ++ suffix)) = some (true, cursor) := by
      simp only [cursor, after, List.map_append, List.append_assoc]
      cases v
      · exact NumeralBoundary.checkedLexer_run_beforeBit p.val before false suffix
      · exact NumeralBoundary.checkedLexer_run_beforeBit p.val before true suffix
    have consumeVariable : variableBit.runFrom 2 variableBit.start cursor =
        some (true, Cursor (markEnd (encodeVar v) ++ after) suffix) := by
      cases v <;> rfl
    have done := NumeralBoundary.checkedLexer.link_continue variableBit variableEntry read rfl consumeVariable
    have chosen := atomTail.link_stop fixedEnd (fun _ => none) done rfl
    have executed := tags.link_continue endings endingEntry (tags_atom p v left suffix) rfl chosen
    have width : (EncodedSuccessor.payload p.val).length + 1 ≤ (Token.atom p v).source.length := by
      simp only [Token.source, List.length_append, EncodedSuccessor.encodeNat_eq p.val, EncodedSuccessor.pack,
        List.length_replicate, List.length_cons, List.length_nil]
      omega
    have budget : 10 + (NumeralBoundary.checkedFuel (EncodedSuccessor.payload p.val).length + 2) ≤
        tokenBoundaryFuel (Token.atom p v).source.length := by
      have bound := numeralFuel_mono width
      have checked := NumeralBoundary.checkedFuel_le_fuel_succ (EncodedSuccessor.payload p.val).length
      unfold tokenBoundaryFuel
      omega
    obtain ⟨more, larger⟩ := Nat.exists_eq_add_of_le budget
    rw [larger]
    have bounded := tokenBoundary.runFrom_add executed more
    simp only [Token.crossed, after, before, List.append_assoc, List.cons_append, List.nil_append] at bounded ⊢
    exact bounded

theorem tokenBoundary_run (token : Token n) (left : List WorkCell) (suffix : Word) :
    tokenBoundary.runFrom (tokenBoundaryFuel token.source.length) tokenBoundary.start
      (Cursor left (cells (token.source ++ suffix))) =
      some (true, Cursor (token.crossed ++ left) (cells suffix)) := by
  simp only [cells, List.map_append]
  apply tokenBoundary_framed_run
  cases suffix with
  | nil => decide
  | cons b bs => change bit b ≠ rejected; cases b <;> decide

/-- After an atom tag, the scanner rejects a missing or noncanonical numeral or
    a canonical numeral with no following variable bit. -/
theorem tokenBoundary_atom_rejected (rest : Word) (left suffix : List WorkCell)
    (blank : (Cursor [] suffix).head = 0)
    (bad : ¬ ∃ index v tail, rest = encodeNat index ++ encodeVar v ++ tail) :
    ∃ out, tokenBoundary.runFrom (tokenBoundaryFuel (encodeNat 1 ++ rest).length) tokenBoundary.start
      (Cursor left (cells (encodeNat 1 ++ rest) ++ suffix)) = some (false, out) := by
  let before := bit false :: bit true :: left
  let start := Cursor (NumeralBoundary.origin :: before) (cells rest ++ suffix)
  have route := tags_atomStart left (cells rest ++ suffix)
  have small : rest.length + 1 ≤ (encodeNat 1 ++ rest).length := by
    simp only [List.length_append]
    change rest.length + 1 ≤ 3 + rest.length
    omega
  have sizeBound := numeralFuel_mono small
  have stopped : ∃ out, atomTail.runFrom (NumeralBoundary.checkedFuel rest.length + 2) atomTail.start start =
      some (false, out) := by
    by_cases canonical : ∃ index tail, rest = encodeNat index ++ tail
    · obtain ⟨index, tail, shape⟩ := canonical
      cases tail with
      | nil =>
        have shape' : rest = encodeNat index := by simpa using shape
        let after := Cursor (cells (encodeNat index).reverse ++ NumeralBoundary.origin :: before) suffix
        have finish : variableBit.runFrom 2 variableBit.start after = some (false, after) := by
          have h : after.head = 0 := blank
          rw [AlphabetMachine.runFrom.eq_2, h]
          rfl
        have done := NumeralBoundary.checkedLexer.link_continue variableBit variableEntry
          (NumeralBoundary.checkedLexer_run_beforeBlank index before suffix blank) rfl finish
        have width : (EncodedSuccessor.payload index).length ≤ rest.length := by
          simp [shape', EncodedSuccessor.encodeNat_eq index, EncodedSuccessor.pack]
        have cost := NumeralBoundary.checkedFuel_mono width
        obtain ⟨more, larger⟩ := Nat.exists_eq_add_of_le (Nat.add_le_add_right cost 2)
        refine ⟨after, ?_⟩
        dsimp only [start]
        rw [larger, shape']
        exact atomTail.runFrom_add done more
      | cons b tail =>
        have impossible : ∃ index v tail, rest = encodeNat index ++ encodeVar v ++ tail := by
          cases b
          · exact ⟨index, .x, tail, by simpa [encodeVar, List.append_assoc] using shape⟩
          · exact ⟨index, .y, tail, by simpa [encodeVar, List.append_assoc] using shape⟩
        exact False.elim (bad impossible)
    · obtain ⟨out, failed⟩ := NumeralBoundary.checkedLexer_reject_framed rest before suffix blank canonical
      have stopped := NumeralBoundary.checkedLexer.link_stop variableBit variableEntry failed rfl
      exact ⟨out, atomTail.runFrom_add stopped 2⟩
  obtain ⟨out, stop⟩ := stopped
  have endRun := atomTail.link_stop fixedEnd (fun _ => none) stop rfl
  have run := tags.link_continue endings endingEntry route rfl endRun
  have checked := NumeralBoundary.checkedFuel_le_fuel_succ rest.length
  have budget : 10 + (NumeralBoundary.checkedFuel rest.length + 2) ≤ tokenBoundaryFuel (encodeNat 1 ++ rest).length := by
    unfold tokenBoundaryFuel
    omega
  obtain ⟨more, bound⟩ := Nat.exists_eq_add_of_le budget
  refine ⟨out, ?_⟩
  rw [bound]
  simp only [cells, List.map_append, List.append_assoc]
  exact tokenBoundary.runFrom_add run more

local syntax "classifyTag " ident : tactic
macro_rules
  | `(tactic| classifyTag $rest:ident) => `(tactic|
      first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl ⟨.falsum, _, rfl⟩)
      | exact Or.inr (Or.inl ⟨.neg, _, rfl⟩)
      | exact Or.inr (Or.inl ⟨.and, _, rfl⟩)
      | exact Or.inr (Or.inl ⟨.some .x, _, rfl⟩)
      | exact Or.inr (Or.inl ⟨.some .y, _, rfl⟩)
      | exact Or.inr (Or.inl ⟨.diagonal .x, _, rfl⟩)
      | exact Or.inr (Or.inl ⟨.diagonal .y, _, rfl⟩)
      | exact Or.inr (Or.inl ⟨.move .x false, _, rfl⟩)
      | exact Or.inr (Or.inl ⟨.move .x true, _, rfl⟩)
      | exact Or.inr (Or.inl ⟨.move .y false, _, rfl⟩)
      | exact Or.inr (Or.inl ⟨.move .y true, _, rfl⟩)
      | exact Or.inr (Or.inl ⟨.pair, _, rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨_, rfl, rfl⟩))
      | cases ($rest:ident) with
        | nil => first | exact Or.inl rfl | exact Or.inr (Or.inr (Or.inr ⟨_, rfl, rfl⟩))
        | cons b tail => cases b <;> classifyTag tail)

set_option maxHeartbeats 1000000 in
private theorem tags_total (input : Word) (left suffix : List WorkCell) (blank : (Cursor [] suffix).head = 0) :
    input = [] ∨ (∃ op : Operator, ∃ tail, input = op.source ++ tail) ∨
      (∃ tail, input = encodeNat 1 ++ tail) ∨
      ∃ out, tags.runFrom 10 tags.start (Cursor left (cells input ++ suffix)) = some (false, out) ∧
        out.head = rejected := by
  cases suffix with
  | nil => classifyTag input
  | cons a tail =>
    change a = 0 at blank
    subst a
    classifyTag input

private theorem tokenBoundary_cases (input : Word) (left suffix : List WorkCell) (blank : (Cursor [] suffix).head = 0) :
    input = [] ∨ (∃ (n : Nat) (token : Token n) (tail : Word), input = token.source ++ tail) ∨
      ∃ out, tokenBoundary.runFrom (tokenBoundaryFuel input.length) tokenBoundary.start
        (Cursor left (cells input ++ suffix)) = some (false, out) := by
  rcases tags_total input left suffix blank with empty | ⟨op, tail, shape⟩ | ⟨rest, shape⟩ | ⟨out, stopped, marker⟩
  · exact Or.inl empty
  · exact Or.inr (Or.inl ⟨0, .operator op, tail, shape⟩)
  · by_cases valid : ∃ index v tail, rest = encodeNat index ++ encodeVar v ++ tail
    · obtain ⟨index, v, tail, restShape⟩ := valid
      let p : Fin (index + 1) := ⟨index, Nat.lt_succ_self index⟩
      refine Or.inr (Or.inl ⟨index + 1, .atom p v, tail, ?_⟩)
      rw [shape, restShape]
      simp [Token.source, p, List.append_assoc]
    · exact Or.inr (Or.inr (shape ▸ tokenBoundary_atom_rejected rest left suffix blank valid))
  · have finish : fixedEnd.runFrom 1 fixedEnd.start out = some (false, out) := by
      rw [AlphabetMachine.runFrom.eq_2, marker]
      rfl
    have called := (atomTail.link_right fixedEnd (fun _ => none) 1 fixedEnd.start out).trans finish
    have rejectedTag := tags.link_continue endings endingEntry stopped rfl called
    have cost : 10 + 1 ≤ tokenBoundaryFuel input.length := by unfold tokenBoundaryFuel; omega
    obtain ⟨more, budget⟩ := Nat.exists_eq_add_of_le cost
    refine Or.inr (Or.inr ⟨out, ?_⟩)
    rw [budget]
    exact tokenBoundary.runFrom_add rejectedTag more

private def moreTokens (accepted : Bool) (next : WorkCell) : Bool := accepted && (next != 0)

abbrev scanBoundaries : AlphabetMachine 7 := tokenBoundary.repeatWhen moreTokens

/-- Token boundaries can be scanned in cubic time (a quadratic per-token
budget, with at most one token for each input bit). -/
def boundaryFuel (size : Nat) : Nat := (size + 1) * tokenBoundaryFuel size

theorem boundaryFuel_cubic (size : Nat) : boundaryFuel size ≤ 4 * (size + 2) ^ 3 := by
  have perToken : tokenBoundaryFuel size ≤ 4 * (size + 2) ^ 2 := by
    unfold tokenBoundaryFuel NumeralBoundary.fuel
    rw [Nat.pow_two, Nat.mul_add size, Nat.mul_add (size + 2)]
    simp only [Nat.add_mul, Nat.mul_add]
    have product : size * (4 * size) = 4 * (size * size) := by ac_rfl
    rw [product]
    omega
  calc
    boundaryFuel size ≤ (size + 2) * (4 * (size + 2) ^ 2) := Nat.mul_le_mul (by omega) perToken
    _ = 4 * ((size + 2) ^ 2 * (size + 2)) := by ac_rfl
    _ = 4 * (size + 2) ^ 3 := by rw [← Nat.pow_succ]

private theorem nextBit (token : Token n) (rest : List WorkCell) :
    ∃ b, (Cursor [] (cells token.source ++ rest)).head = bit b := by
  cases source : token.source with
  | nil =>
    have positive := token.source_nonempty
    simp [source] at positive
  | cons b bs => exact ⟨b, rfl⟩

private theorem sweepTokens (tokens : List (Token n)) (left tail : List WorkCell) (limit : Nat)
    (size : (tokens.flatMap Token.source).length ≤ limit) (blank : (Cursor [] tail).head = 0) :
    scanBoundaries.runFrom ((tokens.length + 1) * tokenBoundaryFuel limit) scanBoundaries.start
      (Cursor left (cells (tokens.flatMap Token.source) ++ tail)) =
      some (true, Cursor (tokens.reverse.flatMap Token.crossed ++ left) tail) := by
  induction tokens generalizing left with
  | nil =>
    have read := tokenBoundary.repeat_stop moreTokens (tokenBoundary_empty left tail blank) (by
      change moreTokens true (Cursor [] tail).head = false
      simp [moreTokens, blank])
    have budget : 11 ≤ tokenBoundaryFuel limit := by unfold tokenBoundaryFuel; omega
    obtain ⟨more, larger⟩ := Nat.exists_eq_add_of_le budget
    simp only [List.length_nil, Nat.zero_add, Nat.one_mul, List.flatMap_nil, List.map_nil, List.reverse_nil,
      List.nil_append]
    rw [larger]
    exact scanBoundaries.runFrom_add read more
  | cons token rest ih =>
    have tokenSize : token.source.length ≤ limit := by
      simp only [List.flatMap_cons, List.length_append] at size
      omega
    have restSize : (rest.flatMap Token.source).length ≤ limit := by
      simp only [List.flatMap_cons, List.length_append] at size
      omega
    have valid : (Cursor [] (cells (rest.flatMap Token.source) ++ tail)).head ≠ rejected := by
      cases rest with
      | nil =>
        change (Cursor [] tail).head ≠ rejected
        rw [blank]
        decide
      | cons next more =>
        simp only [List.flatMap_cons, List.map_append, List.append_assoc]
        obtain ⟨b, head⟩ := nextBit next (cells (more.flatMap Token.source) ++ tail)
        rw [head]
        cases b <;> decide
    have first := tokenBoundary_framed_run token left (cells (rest.flatMap Token.source) ++ tail) valid
    have advance : tokenBoundaryFuel token.source.length ≤ tokenBoundaryFuel limit :=
      Nat.add_le_add_left (numeralFuel_mono tokenSize) 12
    obtain ⟨extra, enlarged⟩ := Nat.exists_eq_add_of_le advance
    have read := tokenBoundary.runFrom_add first extra
    rw [← enlarged] at read
    cases rest with
    | nil =>
      have done := tokenBoundary.repeat_stop moreTokens read (by
        change moreTokens true (Cursor [] tail).head = false
        simp [moreTokens, blank])
      have repeated := scanBoundaries.runFrom_add done (tokenBoundaryFuel limit)
      simp [List.flatMap_cons, Nat.two_mul] at repeated ⊢
      exact repeated
    | cons next others =>
      have readable : moreTokens true (Cursor [] (cells ((next :: others).flatMap Token.source) ++ tail)).head = true := by
        simp only [List.flatMap_cons, List.map_append, List.append_assoc]
        obtain ⟨b, head⟩ := nextBit next (cells (others.flatMap Token.source) ++ tail)
        rw [head]
        cases b <;> rfl
      have complete := tokenBoundary.repeat_continue moreTokens read readable (ih (token.crossed ++ left) restSize)
      simp [List.flatMap_cons, List.reverse_cons, List.map_append, List.append_assoc, Nat.add_mul, Nat.add_comm] at complete ⊢
      exact complete

theorem scanBoundaries_framed_run (tokens : List (Token n)) (left tail : List WorkCell) (blank : (Cursor [] tail).head = 0) :
    let input := tokens.flatMap Token.source
    scanBoundaries.runFrom (boundaryFuel input.length) scanBoundaries.start (Cursor left (cells input ++ tail)) =
      some (true, Cursor (tokens.reverse.flatMap Token.crossed ++ left) tail) := by
  dsimp only
  have count : tokens.length ≤ (tokens.flatMap Token.source).length := by
    induction tokens with
    | nil => simp
    | cons token rest ih =>
      have pos := token.source_nonempty
      simp only [List.flatMap_cons, List.length_cons, List.length_append]
      omega
  have limit := Nat.mul_le_mul_right (tokenBoundaryFuel (tokens.flatMap Token.source).length) (Nat.succ_le_succ count)
  obtain ⟨extra, more⟩ := Nat.exists_eq_add_of_le limit
  unfold boundaryFuel
  rw [more]
  exact scanBoundaries.runFrom_add (sweepTokens tokens left tail _ (Nat.le_refl _) blank) extra

theorem scanBoundaries_run (tokens : List (Token n)) (left : List WorkCell) :
    let input := tokens.flatMap Token.source
    scanBoundaries.runFrom (boundaryFuel input.length) scanBoundaries.start (Cursor left (cells input)) =
      some (true, Cursor (tokens.reverse.flatMap Token.crossed ++ left) []) := by
  have ran := scanBoundaries_framed_run tokens left [] rfl
  simp only [List.append_nil] at ran
  exact ran

private def Token.widen (bound : n ≤ m) : Token n → Token m
  | .operator op => .operator op
  | .atom p v => .atom (p.castLE bound) v

@[simp] private theorem Token.widen_source (bound : n ≤ m) (token : Token n) :
    (token.widen bound).source = token.source := by cases token <;> rfl

private theorem join_token_sources (token : Token n) (rest : List (Token m)) :
    ∃ (k : Nat) (tokens : List (Token k)), token.source ++ rest.flatMap Token.source = tokens.flatMap Token.source := by
  refine ⟨max n m, token.widen (Nat.le_max_left n m) :: rest.map (Token.widen (Nat.le_max_right n m)), ?_⟩
  simp [List.flatMap_map]

private theorem scanBoundaries_cases (size limit : Nat) (input : Word) (left frame : List WorkCell)
    (blank : (Cursor [] frame).head = 0) (sizeBound : input.length ≤ size) (limitBound : input.length ≤ limit) :
    (∃ (n : Nat) (tokens : List (Token n)), input = tokens.flatMap Token.source) ∨
      ∃ out, scanBoundaries.runFrom ((size + 1) * tokenBoundaryFuel limit) scanBoundaries.start
        (Cursor left (cells input ++ frame)) = some (false, out) := by
  induction size generalizing input left with
  | zero => exact Or.inl ⟨0, [], List.length_eq_zero_iff.mp (Nat.le_zero.mp sizeBound)⟩
  | succ size ih =>
    rcases tokenBoundary_cases input left frame blank with empty | ⟨n, token, rest, shape⟩ | ⟨out, stopped⟩
    · exact Or.inl ⟨0, [], empty⟩
    · have shorter : rest.length < input.length := by
        have nonempty := token.source_nonempty
        rw [shape, List.length_append]
        omega
      cases rest with
      | nil => exact Or.inl ⟨n, [token], shape⟩
      | cons b rest =>
        have tailSize : (b :: rest).length ≤ size := by omega
        have tailLimit : (b :: rest).length ≤ limit := by omega
        rcases ih (b :: rest) (token.crossed ++ left) tailSize tailLimit with ⟨m, tokens, read⟩ | ⟨out, failed⟩
        · rw [shape, read]
          exact Or.inl (join_token_sources token tokens)
        · have continuation : moreTokens true (Cursor [] (cells (b :: rest) ++ frame)).head = true := by
            cases b <;> rfl
          have plain : (Cursor [] (cells (b :: rest) ++ frame)).head ≠ rejected := by
            change bit b ≠ rejected
            cases b <;> decide
          have first := tokenBoundary_framed_run token left (cells (b :: rest) ++ frame) plain
          have tokenSize : token.source.length ≤ limit := by
            rw [shape, List.length_append] at limitBound
            omega
          have cost := Nat.add_le_add_left (numeralFuel_mono tokenSize) 12
          obtain ⟨more, raised⟩ := Nat.exists_eq_add_of_le cost
          have read := tokenBoundary.runFrom_add first more
          change tokenBoundaryFuel limit = tokenBoundaryFuel token.source.length + more at raised
          rw [← raised] at read
          have next := tokenBoundary.repeat_continue moreTokens read continuation failed
          refine Or.inr ⟨out, ?_⟩
          rw [shape]
          simp only [cells, List.map_append, List.append_assoc]
          rw [show size + 1 + 1 = 1 + (size + 1) by omega, Nat.add_mul, Nat.one_mul]
          exact next
    · have budget : tokenBoundaryFuel input.length ≤ (size + 1 + 1) * tokenBoundaryFuel limit := by
        have more := Nat.le_mul_of_pos_left (tokenBoundaryFuel limit) (show 0 < size + 1 + 1 by omega)
        exact Nat.le_trans (Nat.add_le_add_left (numeralFuel_mono limitBound) 12) more
      obtain ⟨extra, raised⟩ := Nat.exists_eq_add_of_le budget
      refine Or.inr ⟨out, ?_⟩
      rw [raised]
      exact scanBoundaries.runFrom_add (tokenBoundary.repeat_stop moreTokens stopped rfl) extra

/-- On every binary body, the scanner either marks a sequence of canonical tokens
    or rejects within the same cubic budget. Indices in the witness are unconstrained
    by the vocabulary header. -/
theorem scanBoundaries_total_framed (input : Word) (left frame : List WorkCell) (blank : (Cursor [] frame).head = 0) :
    ∃ answer out, scanBoundaries.runFrom (boundaryFuel input.length) scanBoundaries.start
      (Cursor left (cells input ++ frame)) = some (answer, out) ∧
      if answer then ∃ (n : Nat) (tokens : List (Token n)), input = tokens.flatMap Token.source ∧
        out = Cursor (tokens.reverse.flatMap Token.crossed ++ left) frame
      else ¬ ∃ (n : Nat) (tokens : List (Token n)), input = tokens.flatMap Token.source := by
  rcases scanBoundaries_cases input.length input.length input left frame blank (Nat.le_refl _) (Nat.le_refl _) with
    ⟨n, tokens, shape⟩ | ⟨out, failed⟩
  · refine ⟨true, _, ?_, n, tokens, shape, rfl⟩
    rw [shape]
    exact scanBoundaries_framed_run tokens left frame blank
  · refine ⟨false, out, failed, ?_⟩
    rintro ⟨n, tokens, shape⟩
    rw [shape] at failed
    have accepted := scanBoundaries_framed_run tokens left frame blank
    exact Bool.noConfusion (congrArg Prod.fst (Option.some.inj (accepted.symm.trans failed)))

private def restore (a : WorkCell) : WorkCell :=
  if a = NumeralBoundary.origin || a = endBit true then bit true
  else if a = endBit false then bit false else a

private theorem restore_bit (b : Bool) : restore (bit b) = bit b := by cases b <;> rfl

theorem Token.crossed_restore (token : Token n) : token.crossed.map restore = cells token.source.reverse := by
  have preserve (w : Word) : (cells w).map restore = cells w := by
    simp [List.map_map, Function.comp_def, restore_bit]
  have preservedEnd (w : Word) : (markEnd w).map restore = cells w.reverse := by
    cases h : w.reverse with
    | nil => simp [markEnd, h]
    | cons b rest =>
      have recover : restore (endBit b) = bit b := by cases b <;> rfl
      simp [markEnd, h, recover, preserve]
  cases token with
  | operator op => exact preservedEnd _
  | atom p v =>
    have tag : encodeNat 1 = [true, false, true] := by decide
    simp [Token.crossed, Token.source, tag, List.reverse_append, List.map_append, List.append_assoc, preserve, preservedEnd,
      show restore NumeralBoundary.origin = bit true from rfl, restore_bit]

private def afterHeader (b : Bool) : Option (Fin scanBoundaries.states) :=
  if b then some scanBoundaries.start else none

def bodyStart : WorkCell := 5

def scanInputBoundaries : AlphabetMachine 7 := (locateHeaderWith bodyStart).link scanBoundaries afterHeader

/-- Scan all tokens after the unary signature, leaving a blank-headed frame to their right. -/
theorem scanInputBoundaries_framed_run (count : Nat) (tokens : List (Token n)) (tail : List WorkCell)
    (blank : (Cursor [] tail).head = 0) :
    let body := tokens.flatMap Token.source
    scanInputBoundaries.runFrom (count + 2 + boundaryFuel body.length) scanInputBoundaries.start
      (Cursor [] (List.replicate count (bit true) ++ bit false :: (cells body ++ tail))) = some (true, Cursor
        (tokens.reverse.flatMap Token.crossed ++ bodyStart :: List.replicate count (bit true)) tail) := by
  dsimp only
  exact (locateHeaderWith bodyStart).link_continue scanBoundaries afterHeader (locateHeaderWith_framed_run bodyStart count _)
    rfl (scanBoundaries_framed_run tokens _ tail blank)

theorem scanInputBoundaries_malformed_body (count : Nat) (body : Word) (tail : List WorkCell)
    (blank : (Cursor [] tail).head = 0)
    (bad : ¬ ∃ (n : Nat) (tokens : List (Token n)), body = tokens.flatMap Token.source) :
    ∃ out, scanInputBoundaries.runFrom (count + 2 + boundaryFuel body.length) scanInputBoundaries.start
      (Cursor [] (List.replicate count (bit true) ++ bit false :: (cells body ++ tail))) = some (false, out) := by
  obtain ⟨answer, out, run, correct⟩ := scanBoundaries_total_framed body (bodyStart :: List.replicate count (bit true)) tail blank
  cases answer with
  | true =>
    obtain ⟨n, tokens, shape, _⟩ := correct
    exact False.elim (bad ⟨n, tokens, shape⟩)
  | false =>
    exact ⟨out, (locateHeaderWith bodyStart).link_continue scanBoundaries afterHeader
      (locateHeaderWith_framed_run bodyStart count _) rfl run⟩

theorem scanInputBoundaries_run (count : Nat) (tokens : List (Token n)) :
    let body := tokens.flatMap Token.source
    let input := List.replicate count true ++ false :: body
    scanInputBoundaries.runFrom (count + 2 + boundaryFuel body.length) scanInputBoundaries.start
      (AlphabetTape.binaryInput 5 input) = some (true, Cursor
        (tokens.reverse.flatMap Token.crossed ++ bodyStart :: List.replicate count (bit true)) []) := by
  dsimp only
  rw [AlphabetTape.binaryInput_pointRight, List.map_append, List.map_replicate, List.map_cons]
  have ran := scanInputBoundaries_framed_run count tokens [] rfl
  simp only [List.append_nil] at ran
  exact ran

/-- On a guarded sentence, the raw-input machine locates every token boundary
and retains the token cells on the shared work tape. -/
theorem scanEncodedBoundaries_run (n : Nat) (p : Guarded.Guarded n) :
    let body := encodeSyntax p
    let input := encode n p
    let fuel := (AlphabetMachine.packer 5).time input.length +
      (n + 2 + boundaryFuel body.length) * AlphabetMachine.instructionBound 7
    ∃ (tokens : List (Token n)) (out : Tape), tokens.flatMap Token.source = body ∧
      scanInputBoundaries.fromBinary.run fuel input = some (true, out) ∧
      out.SameContents (Cursor (tokens.reverse.flatMap Token.crossed ++ bodyStart ::
        List.replicate n (bit true)) []).encoded := by
  dsimp only
  have scanned := (scan_iff_formula (input := encodeSyntax p)).mpr ⟨p, rfl, rfl⟩
  obtain ⟨tokens, _, source, _, _, _⟩ := scan_plan scanned
  have run := scanInputBoundaries_run n tokens
  dsimp only at run
  rw [source] at run
  obtain ⟨out, executed, same⟩ := scanInputBoundaries.fromBinary_run run
  exact ⟨tokens, out, source, executed, same⟩

theorem scanEncodedBoundaries_cubic (n : Nat) (p : Guarded.Guarded n) :
    let body := encodeSyntax p
    let input := encode n p
    ∃ (tokens : List (Token n)) (out : Tape), tokens.flatMap Token.source = body ∧
      scanInputBoundaries.fromBinary.run (196 * (input.length + 2) ^ 3) input = some (true, out) ∧
      out.SameContents (Cursor (tokens.reverse.flatMap Token.crossed ++ bodyStart ::
        List.replicate n (bit true)) []).encoded := by
  dsimp only
  let size := (encode n p).length
  have shape : size = n + 1 + (encodeSyntax p).length := by simp [size, encode, Nat.add_comm, Nat.add_assoc]
  have cube := Nat.pow_le_pow_left (show (encodeSyntax p).length + 2 ≤ size + 2 by omega) 3
  have body := Nat.le_trans (boundaryFuel_cubic (encodeSyntax p).length) (Nat.mul_le_mul_left 4 cube)
  have sq : (size + 2) ^ 2 ≤ (size + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have head : n + 2 ≤ (size + 2) ^ 3 := by
    have linear : size + 2 ≤ (size + 2) ^ 3 := by
      simpa using (Nat.pow_le_pow_right (n := size + 2) (by omega) (show 1 ≤ 3 by decide))
    omega
  have packed : (AlphabetMachine.packer 5).time size ≤ 56 * (size + 2) ^ 2 :=
    (AlphabetMachine.packer 5).time_quadratic size
  have packedCube := Nat.le_trans packed (Nat.mul_le_mul_left 56 sq)
  have logical : n + 2 + boundaryFuel (encodeSyntax p).length ≤ 5 * (size + 2) ^ 3 := by omega
  have physical := Nat.mul_le_mul_right 28 logical
  rw [Nat.mul_comm (5 * (size + 2) ^ 3) 28, ← Nat.mul_assoc] at physical
  have bound : (AlphabetMachine.packer 5).time size +
      (n + 2 + boundaryFuel (encodeSyntax p).length) * AlphabetMachine.instructionBound 7 ≤
      196 * (size + 2) ^ 3 := by
    change (AlphabetMachine.packer 5).time size + (n + 2 + boundaryFuel (encodeSyntax p).length) * 28 ≤ _
    omega
  obtain ⟨tokens, out, source, executed, same⟩ := scanEncodedBoundaries_run n p
  exact ⟨tokens, out, source, scanInputBoundaries.fromBinary.run_mono bound executed, same⟩

private def isEnd (a : WorkCell) : Bool := a == endBit false || a == endBit true

def isBoundary (a : WorkCell) : Bool := isEnd a || a == bodyStart

private def interiorCell (a : WorkCell) : Bool := a == bit false || a == bit true || a == NumeralBoundary.origin

private theorem interior_bit (b : Bool) : interiorCell (bit b) = true := by cases b <;> rfl

private theorem marked_split (w : Word) (nonempty : w ≠ []) :
    ∃ b rest, markEnd w = endBit b :: rest ∧ ∀ a ∈ rest, interiorCell a = true := by
  cases form : w.reverse with
  | nil =>
    have empty : w = [] := by simpa using congrArg List.reverse form
    exact (nonempty empty).elim
  | cons b rest =>
    refine ⟨b, cells rest, by simp [markEnd, form], ?_⟩
    intro a member
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp member
    exact interior_bit x

private theorem Token.crossed_split (token : Token n) :
    ∃ b rest, token.crossed = endBit b :: rest ∧ ∀ a ∈ rest, interiorCell a = true := by
  cases token with
  | operator op => exact marked_split op.source (List.length_pos_iff.mp (Token.source_nonempty (.operator op : Token n)))
  | atom p v =>
    have frame (b : Bool) :
        ∃ last rest, (endBit b :: (cells (encodeNat p.val).reverse ++ [NumeralBoundary.origin, bit false, bit true])) =
          endBit last :: rest ∧ ∀ a ∈ rest, interiorCell a = true := by
      refine ⟨b, _, rfl, ?_⟩
      intro a member
      rcases List.mem_append.mp member with h | h
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
        exact interior_bit x
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> rfl
    cases v
    · exact frame false
    · exact frame true

theorem Token.crossed_boundary (token : Token n) (left : List WorkCell) :
    ∃ b rest, token.crossed ++ left = b :: rest ∧ isBoundary b = true := by
  obtain ⟨last, rest, form, _⟩ := token.crossed_split
  exact ⟨endBit last, rest ++ left, by rw [form]; rfl, by cases last <;> rfl⟩

theorem Token.crossed_regular (token : Token n) :
    ∀ a ∈ token.crossed, a ≠ 0 ∧ a ≠ bodyStart ∧ a ≠ (4 : Cell 7) := by
  obtain ⟨last, rest, shape, inner⟩ := token.crossed_split
  intro a ha
  rw [shape] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · cases last <;> decide
  · have key := inner a ha
    simp only [interiorCell, Bool.or_eq_true, beq_iff_eq] at key
    rcases key with (rfl | rfl) | rfl <;> decide

/-! Recover the last marked token in place. The preceding boundary cell is
left intact so that the caller can move on to the previous token. -/
abbrev rewindMarkedToken : AlphabetMachine 7 where
  states := 4
  start := 0
  transition q a :=
    if q.val = 0 then .step 1 a .left
    else if q.val = 1 then
      if isEnd a then .step 2 (restore a) .left else .halt false
    else if q.val = 2 then
      if isBoundary a then .step 3 a .right
      else if interiorCell a then .step 2 (restore a) .left else .halt false
    else .halt true

theorem rewindMarkedToken_run (token : Token n) (wall next : WorkCell) (left right : List WorkCell)
    (boundary : isBoundary wall = true) :
    rewindMarkedToken.runFrom (token.source.length + 3) rewindMarkedToken.start
      (Cursor (token.crossed ++ wall :: left) (next :: right)) =
      some (true, Cursor (wall :: left) (cells token.source ++ next :: right)) := by
  obtain ⟨b, inner, form, inside⟩ := token.crossed_split
  have read : rewindMarkedToken.Steps 1 0 (Cursor (token.crossed ++ wall :: left) (next :: right))
      1 (AlphabetTape.pointLeft (endBit b :: (inner ++ wall :: left)) (next :: right)) := by
    rw [form]
    exact .one (a := next) (d := .left) rfl
  have endStep : rewindMarkedToken.Steps 1 1
      (AlphabetTape.pointLeft (endBit b :: (inner ++ wall :: left)) (next :: right))
      2 (AlphabetTape.pointLeft (inner ++ wall :: left) (bit b :: next :: right)) := by
    apply AlphabetMachine.Steps.one (a := bit b) (d := .left)
    cases b <;> rfl
  have each : ∀ a ∈ inner, rewindMarkedToken.transition 2 a = .step 2 (restore a) .left := by
    intro a h
    have valid := inside a h
    have openCell : isBoundary a = false := by
      simp only [interiorCell, Bool.or_eq_true, beq_iff_eq] at valid
      rcases valid with (rfl | rfl) | rfl <;> rfl
    change (if isBoundary a then AlphabetAction.step (3 : Fin 4) a .right
      else if interiorCell a then .step 2 (restore a) .left else .halt false) = _
    simp [openCell, valid]
  have restoreInner := rewindMarkedToken.sweepLeft 2 restore inner (wall :: left) (bit b :: next :: right) each
  have body : inner.reverse.map restore ++ bit b :: (next :: right) = cells token.source ++ next :: right := by
    have recover : restore (endBit b) = bit b := by cases b <;> rfl
    have whole := congrArg List.reverse token.crossed_restore
    rw [form] at whole
    simp only [List.map_cons, List.reverse_cons, List.reverse_reverse, ← List.map_reverse, recover] at whole
    simpa only [List.append_assoc, List.singleton_append] using
      congrArg (fun xs => xs ++ next :: right) whole
  have stop : rewindMarkedToken.Steps 1 2
      (AlphabetTape.pointLeft (wall :: left) (inner.reverse.map restore ++ bit b :: next :: right))
      3 (Cursor (wall :: left) (cells token.source ++ next :: right)) := by
    rw [← body]
    apply AlphabetMachine.Steps.one (a := wall) (d := .right)
    change (if isBoundary wall then AlphabetAction.step (3 : Fin 4) wall .right
      else if interiorCell wall then .step 2 (restore wall) .left else .halt false) = _
    simp [boundary]
  have length := congrArg List.length token.crossed_restore
  simp only [form, List.length_map, List.length_reverse, List.length_cons] at length
  exact (read.trans (endStep.trans (restoreInner.trans stop))).runFrom rfl (by omega)

/-- A nonempty scan leaves a recognizable boundary immediately before each token. -/
theorem markedToken_preceding_boundary (remaining : List (Token n)) (left : List WorkCell) :
    ∃ wall rest, remaining.flatMap Token.crossed ++ bodyStart :: left = wall :: rest ∧ isBoundary wall = true := by
  cases remaining with
  | nil => exact ⟨bodyStart, left, rfl, rfl⟩
  | cons token more =>
    simpa only [List.flatMap_cons, List.append_assoc] using
      (token.crossed_boundary (more.flatMap Token.crossed ++ bodyStart :: left))

def scanAndRewindLast : AlphabetMachine 7 :=
  scanInputBoundaries.link rewindMarkedToken fun accepted => if accepted then some rewindMarkedToken.start else none

theorem scanAndRewindLast_run (count : Nat) (earlier : List (Token n)) (last : Token n) :
    let body := (earlier ++ [last]).flatMap Token.source
    let input := List.replicate count true ++ false :: body
    scanAndRewindLast.runFrom (count + 2 + boundaryFuel body.length + (last.source.length + 3))
      scanAndRewindLast.start (AlphabetTape.binaryInput 5 input) =
      some (true, Cursor (earlier.reverse.flatMap Token.crossed ++ bodyStart ::
        List.replicate count (bit true)) (cells last.source ++ [0])) := by
  dsimp only
  let prefixCells := earlier.reverse.flatMap Token.crossed ++ bodyStart :: List.replicate count (bit true)
  obtain ⟨wall, left, separator, boundary⟩ :=
    markedToken_preceding_boundary earlier.reverse (List.replicate count (bit true))
  have scanned := scanInputBoundaries_run count (earlier ++ [last])
  dsimp only at scanned
  have order : (earlier ++ [last]).reverse.flatMap Token.crossed ++ bodyStart :: List.replicate count (bit true) =
      last.crossed ++ prefixCells := by
    simp [prefixCells, List.reverse_append, List.append_assoc]
  rw [order] at scanned
  change prefixCells = wall :: left at separator
  rw [separator] at scanned
  have recovered := rewindMarkedToken_run last wall 0 left [] boundary
  have joined := scanInputBoundaries.link_continue rewindMarkedToken
    (fun b => if b then some rewindMarkedToken.start else none) scanned rfl recovered
  rw [← separator] at joined
  exact joined

/-- The raw-input machine can recover the final token at its original tape
location. Every preceding token stays marked for a later pass. -/
theorem scanAndRewindLast_binary_run (count : Nat) (earlier : List (Token n)) (last : Token n) :
    let body := (earlier ++ [last]).flatMap Token.source
    let input := List.replicate count true ++ false :: body
    let fuel := (AlphabetMachine.packer 5).time input.length +
      (count + 2 + boundaryFuel body.length + (last.source.length + 3)) * AlphabetMachine.instructionBound 7
    ∃ out, scanAndRewindLast.fromBinary.run fuel input = some (true, out) ∧
      out.SameContents (Cursor (earlier.reverse.flatMap Token.crossed ++ bodyStart ::
        List.replicate count (bit true)) (cells last.source ++ [0])).encoded :=
  scanAndRewindLast.fromBinary_run (scanAndRewindLast_run count earlier last)

end FO2PO.Decoding.GuardedWord

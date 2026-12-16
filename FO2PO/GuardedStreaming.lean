import FO2PO.GuardedMacros

/-! Translate a guarded input as a stream of tokens. A count of pending operands
certifies the shape of the entire prefix word without constructing a formula tree. -/
namespace FO2PO.Decoding.GuardedWord

open Statements

private def readDirection : Parser Bool
  | b :: w => some (b, w)
  | [] => none

private def tokenCandidate (n : Nat) : Parser (Token n) := fun w => do
  let (tag, rest) ← readNat w
  let withVar := fun (op : Var → Operator) =>
    (readVar rest).map fun (v, rest) => (Token.operator (op v), rest)
  match tag with
  | 0 => some (.operator .falsum, rest)
  | 1 => do
    let (p, rest) ← readIndex n rest
    let (v, rest) ← readVar rest
    some (.atom p v, rest)
  | 2 => some (.operator .neg, rest)
  | 3 => some (.operator .and, rest)
  | 4 => withVar .some
  | 5 => withVar .diagonal
  | 6 => do
    let (v, rest) ← readVar rest
    let (d, rest) ← readDirection rest
    some (.operator (.move v d), rest)
  | 7 => some (.operator .pair, rest)
  | _ => none

def readToken (n : Nat) : Parser (Token n) := fun w => do
  let (token, tail) ← tokenCandidate n w
  if token.source ++ tail == w then some (token, tail) else none

private theorem candidate_source (token : Token n) (tail : Word) :
    tokenCandidate n (token.source ++ tail) = some (token, tail) := by
  cases token with
  | atom p v => simp [tokenCandidate, Token.source, List.append_assoc]
  | operator op => cases op <;> simp [tokenCandidate, Token.source, Operator.source, readDirection, List.append_assoc]

@[simp] theorem readToken_source (token : Token n) (tail : Word) :
    readToken n (token.source ++ tail) = some (token, tail) := by
  simp [readToken, candidate_source]

theorem readToken_eq_some_iff {w rest : Word} {token : Token n} :
    readToken n w = some (token, rest) ↔ token.source ++ rest = w := by
  constructor
  · unfold readToken
    cases candidate : tokenCandidate n w with
    | none => simp
    | some result =>
      obtain ⟨t, remainder⟩ := result
      simp only [Option.bind_eq_bind, Option.bind_some]
      split
      · rename_i equal
        intro result
        cases Option.some.inj result
        exact beq_iff_eq.mp equal
      · simp
  · rintro rfl
    exact readToken_source token rest

private def children : Guarded.Guarded n → List (Guarded.Guarded n)
  | .falsum | .atom .. => []
  | .neg p | .some _ p | .diagonal _ p | .move _ _ p | .pair p => [p]
  | .and p q => [p, q]

private def headToken : Guarded.Guarded n → Token n
  | .falsum => .operator .falsum
  | .atom p v => .atom p v
  | .neg _ => .operator .neg
  | .and .. => .operator .and
  | .some v _ => .operator (.some v)
  | .diagonal v _ => .operator (.diagonal v)
  | .move v d _ => .operator (.move v d)
  | .pair _ => .operator .pair

private def forestSource (xs : List (Guarded.Guarded n)) : Word := xs.flatMap encodeSyntax
private def forestTarget (xs : List (Guarded.Guarded n)) : Word := xs.flatMap fun p => encodeFormula (Guarded.translate p)
private def forestNodes (xs : List (Guarded.Guarded n)) : Nat := (xs.map Guarded.nodes).sum

@[simp] private theorem forestSource_cons (p : Guarded.Guarded n) (xs : List (Guarded.Guarded n)) :
    forestSource (p :: xs) = encodeSyntax p ++ forestSource xs := by simp [forestSource]

@[simp] private theorem forestTarget_cons (p : Guarded.Guarded n) (xs : List (Guarded.Guarded n)) :
    forestTarget (p :: xs) = encodeFormula (Guarded.translate p) ++ forestTarget xs := by simp [forestTarget]

@[simp] private theorem forestNodes_cons (p : Guarded.Guarded n) (xs : List (Guarded.Guarded n)) :
    forestNodes (p :: xs) = Guarded.nodes p + forestNodes xs := by simp [forestNodes]

private theorem arity_head (p : Guarded.Guarded n) : (children p).length = (headToken p).arity := by
  cases p <;> rfl

private theorem source_head (p : Guarded.Guarded n) :
    encodeSyntax p = (headToken p).source ++ forestSource (children p) := by
  cases p <;> simp [headToken, children, Token.source, Operator.source, encodeSyntax, forestSource, List.append_assoc]

private theorem target_head (p : Guarded.Guarded n) :
    encodeFormula (Guarded.translate p) = (headToken p).target ++ forestTarget (children p) := by
  cases p <;> simp [headToken, children, Token.target, translated_atom_encoding, forestTarget, List.append_assoc]

private theorem nodes_head (p : Guarded.Guarded n) :
    Guarded.nodes p = forestNodes (children p) + 1 := by
  cases p <;> simp [children, Guarded.nodes, forestNodes] <;> omega

private theorem assemble (t : Token n) (args : List (Guarded.Guarded n)) (length : args.length = t.arity) :
    ∃ p, headToken p = t ∧ children p = args := by
  cases t with
  | atom index v =>
    have empty : args = [] := List.eq_nil_of_length_eq_zero length
    subst args
    exact ⟨.atom index v, rfl, rfl⟩
  | operator op =>
    cases op with
    | falsum =>
      have empty : args = [] := List.eq_nil_of_length_eq_zero length
      subst args
      exact ⟨.falsum, rfl, rfl⟩
    | and =>
      rw [List.eq_getElem_of_length_eq_two args (show args.length = 2 from length)]
      exact ⟨.and _ _, rfl, rfl⟩
    | neg | some v | diagonal v | move v d | pair =>
      obtain ⟨arg, rfl⟩ := List.length_eq_one_iff.mp length
      first | exact ⟨.neg arg, rfl, rfl⟩ | exact ⟨.some v arg, rfl, rfl⟩ |
        exact ⟨.diagonal v arg, rfl, rfl⟩ | exact ⟨.move v d arg, rfl, rfl⟩ | exact ⟨.pair arg, rfl, rfl⟩

private theorem attach (t : Token n) (pending : Nat) (xs : List (Guarded.Guarded n))
    (length : xs.length = pending + t.arity) :
    ∃ formed : List (Guarded.Guarded n), formed.length = pending + 1 ∧
      forestNodes formed = forestNodes xs + 1 ∧
      forestSource formed = t.source ++ forestSource xs ∧ forestTarget formed = t.target ++ forestTarget xs := by
  have enough : t.arity ≤ xs.length := by omega
  have size : (xs.take t.arity).length = t.arity := by simp [List.length_take, Nat.min_eq_left enough]
  obtain ⟨p, htoken, hchildren⟩ := assemble t (xs.take t.arity) size
  refine ⟨p :: xs.drop t.arity, ?_, ?_, ?_, ?_⟩
  · simp [List.length_drop, length]
  · rw [forestNodes_cons, nodes_head, hchildren]
    have split : forestNodes (xs.take t.arity ++ xs.drop t.arity) = forestNodes xs := by rw [List.take_append_drop]
    simp only [forestNodes, List.map_append, List.sum_append] at split ⊢
    omega
  · rw [forestSource_cons, source_head, htoken, hchildren, List.append_assoc]
    congr 1
    simp only [forestSource, ← List.flatMap_append, List.take_append_drop]
  · rw [forestTarget_cons, target_head, htoken, hchildren, List.append_assoc]
    congr 1
    simp only [forestTarget, ← List.flatMap_append, List.take_append_drop]

/-- Consume exactly the tokens filling the pending operand slots. Fuel limits
the number of tokens, and unexpected trailing words are rejected. -/
def scan (n : Nat) : Nat → Nat → Word → Option Word
  | _, 0, w => if w.isEmpty then some [] else none
  | 0, _ + 1, _ => none
  | fuel + 1, pending + 1, w => do
    let (token, rest) ← readToken n w
    (scan n fuel (pending + token.arity) rest).map (token.target ++ ·)

private theorem scan_zero_pending (n fuel : Nat) (input output : Word) :
    scan n fuel 0 input = some output ↔ input = [] ∧ output = [] := by
  cases fuel <;> cases input <;> simp [scan, eq_comm]

private theorem scan_empty_forest (n fuel : Nat) (input output : Word) :
    scan n fuel 0 input = some output ↔ ∃ xs : List (Guarded.Guarded n),
      xs.length = 0 ∧ forestNodes xs ≤ fuel ∧ forestSource xs = input ∧ forestTarget xs = output := by
  rw [scan_zero_pending]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨[], rfl, Nat.zero_le _, rfl, rfl⟩
  · rintro ⟨xs, length, _, source, target⟩
    have empty := List.eq_nil_of_length_eq_zero length
    subst xs
    exact ⟨source.symm, target.symm⟩

private theorem scan_iff_forest (n fuel pending : Nat) (input output : Word) :
    scan n fuel pending input = some output ↔ ∃ xs : List (Guarded.Guarded n),
      xs.length = pending ∧ forestNodes xs ≤ fuel ∧ forestSource xs = input ∧ forestTarget xs = output := by
  induction fuel generalizing pending input output with
  | zero =>
    cases pending with
    | zero => exact scan_empty_forest n 0 input output
    | succ pending =>
      simp only [scan, reduceCtorEq, false_iff]
      rintro ⟨xs, length, count, _, _⟩
      cases xs with
      | nil => simp at length
      | cons p ps =>
        rw [forestNodes_cons, nodes_head] at count
        omega
  | succ fuel ih =>
    cases pending with
    | zero => exact scan_empty_forest n (fuel + 1) input output
    | succ pending =>
      constructor
      · intro run
        cases read : readToken n input with
        | none => simp [scan, read] at run
        | some result =>
          obtain ⟨token, rest⟩ := result
          cases next : scan n fuel (pending + token.arity) rest with
          | none => simp [scan, read, next] at run
          | some translated =>
            have joined : token.target ++ translated = output := by simpa [scan, read, next] using run
            obtain ⟨xs, length, budget, source, target⟩ := (ih _ _ _).mp next
            obtain ⟨formed, len, count, parsed, compiled⟩ := attach token pending xs length
            refine ⟨formed, len, by omega, ?_, ?_⟩
            · rw [parsed, source]
              exact readToken_eq_some_iff.mp read
            · rwa [compiled, target]
      · rintro ⟨xs, length, budget, source, target⟩
        cases xs with
        | nil => simp at length
        | cons p ps =>
          let rest := children p ++ ps
          have nextLength : rest.length = pending + (headToken p).arity := by
            simp only [rest, List.length_append, arity_head, List.length_cons] at length ⊢
            omega
          have nextBudget : forestNodes rest ≤ fuel := by
            rw [forestNodes_cons, nodes_head] at budget
            simp only [rest, forestNodes, List.map_append, List.sum_append] at budget ⊢
            omega
          have parsed : (headToken p).source ++ forestSource rest = input := by
            rw [forestSource_cons, source_head] at source
            simpa only [rest, forestSource, List.flatMap_append, List.append_assoc] using source
          have compiled : (headToken p).target ++ forestTarget rest = output := by
            rw [forestTarget_cons, target_head] at target
            simpa only [rest, forestTarget, List.flatMap_append, List.append_assoc] using target
          have read := readToken_eq_some_iff.mpr parsed
          have next := (ih _ _ _).mpr ⟨rest, nextLength, nextBudget, rfl, rfl⟩
          simp [scan, read, next, compiled]

theorem scan_iff_formula {n : Nat} {input output : Word} :
    scan n input.length 1 input = some output ↔ ∃ p : Guarded.Guarded n,
      encodeSyntax p = input ∧ encodeFormula (Guarded.translate p) = output := by
  rw [scan_iff_forest]
  constructor
  · rintro ⟨xs, length, _, source, target⟩
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp length
    exact ⟨p, by simpa [forestSource] using source, by simpa [forestTarget] using target⟩
  · rintro ⟨p, source, target⟩
    refine ⟨[p], rfl, ?_, by simpa [forestSource] using source, by simpa [forestTarget] using target⟩
    simpa [forestNodes, source] using nodes_le p

/-- The successful scan partitions the input into tokens and concatenates their exact
machine outputs. The step bound sums the isolated token runs. -/
theorem scan_plan {n fuel pending : Nat} {input output : Word} (run : scan n fuel pending input = some output) :
    ∃ tokens : List (Token n), tokens.length ≤ fuel ∧ tokens.flatMap Token.source = input ∧
      tokens.flatMap Token.target = output ∧
      (tokens.map fun t => Token.time t.source.length).sum ≤ (Operator.time + 74) * input.length ∧
      output.length ≤ 80 * input.length := by
  induction fuel generalizing pending input output with
  | zero =>
    cases pending with
    | zero =>
      obtain ⟨rfl, rfl⟩ := (scan_zero_pending n 0 input output).mp run
      exact ⟨[], Nat.le_refl _, rfl, rfl, Nat.zero_le _, Nat.zero_le _⟩
    | succ p => simp [scan] at run
  | succ fuel ih =>
    cases pending with
    | zero =>
      obtain ⟨rfl, rfl⟩ := (scan_zero_pending n (fuel + 1) input output).mp run
      exact ⟨[], Nat.zero_le _, rfl, rfl, Nat.zero_le _, Nat.zero_le _⟩
    | succ pending =>
      cases read : readToken n input with
      | none => simp [scan, read] at run
      | some result =>
        obtain ⟨token, rest⟩ := result
        cases next : scan n fuel (pending + token.arity) rest with
        | none => simp [scan, read, next] at run
        | some translated =>
          have joined : output = token.target ++ translated := by
            have eq : token.target ++ translated = output := by simpa [scan, read, next] using run
            exact eq.symm
          have first := readToken_eq_some_iff.mp read
          obtain ⟨tokens, count, source, target, time, size⟩ := ih next
          refine ⟨token :: tokens, Nat.succ_le_succ count, ?_, ?_, ?_, ?_⟩
          · simpa only [List.flatMap_cons, source] using first
          · simpa only [List.flatMap_cons, target] using joined.symm
          · rw [← first, List.length_append, Nat.mul_add, List.map_cons, List.sum_cons]
            exact Nat.add_le_add (Token.time_le_linear token.source_nonempty) time
          · rw [← first, joined, List.length_append, List.length_append, Nat.mul_add]
            exact Nat.add_le_add token.target_length_le size

def closureWord : Word :=
  encodeNat 4 ++ encodeNat 6 ++ encodeVar .x ++ encodeNat 4 ++
  encodeNat 4 ++ encodeNat 6 ++ encodeVar .y ++ encodeNat 4

theorem sentence_format (p : Guarded.Guarded n) :
    encodeInput ⟨Guarded.signature n, Guarded.sentence p⟩ =
      encodeList encodeNat (Guarded.signature n) ++ closureWord ++ encodeFormula (Guarded.translate p) := by
  simp [encodeInput, Guarded.sentence, Formula.all, encodeFormula, closureWord, List.append_assoc]

private def scanWord (input : Word) : Option Word := do
  let (n, rest) ← unary input
  let result ← scan n rest.length 1 rest
  some (encodeList encodeNat (Guarded.signature n) ++ closureWord ++ result)

/-- Translate directly from the input word. Invalid syntax is mapped to the empty word. -/
def streamReduce (input : Word) : Word := (scanWord input).getD []

private theorem scanWord_sound {input output : Word} (run : scanWord input = some output) :
    ∃ (n : Nat) (p : Guarded.Guarded n), encode n p = input ∧
      encodeInput ⟨Guarded.signature n, Guarded.sentence p⟩ = output := by
  cases parsed : unary input with
  | none => simp [scanWord, parsed] at run
  | some result =>
    obtain ⟨n, rest⟩ := result
    cases body : scan n rest.length 1 rest with
    | none => simp [scanWord, parsed, body] at run
    | some encoded =>
      obtain ⟨p, source, target⟩ := scan_iff_formula.mp body
      refine ⟨n, p, ?_, ?_⟩
      · simp only [encode, source, unary_eq_some parsed]
      · rw [sentence_format, target]
        simpa [scanWord, parsed, body] using run

private theorem scanWord_encode (n : Nat) (p : Guarded.Guarded n) :
    scanWord (encode n p) = some (encodeInput ⟨Guarded.signature n, Guarded.sentence p⟩) := by
  have body := (@scan_iff_formula n (encodeSyntax p) (encodeFormula (Guarded.translate p))).mpr ⟨p, rfl, rfl⟩
  rw [sentence_format]
  simp [scanWord, encode, unary_replicate, body]

theorem streamReduce_eq_reduce (input : Word) : streamReduce input = reduce input := by
  cases read : scanWord input with
  | none =>
    have absent : decode input = none := by
      cases parsed : decode input with
      | none => rfl
      | some result =>
        obtain ⟨n, p⟩ := result
        have compiled := scanWord_encode n p
        rw [decode_eq_some_iff.mp parsed, read] at compiled
        cases compiled
    simp [streamReduce, read, reduce, absent]
  | some result =>
    obtain ⟨n, p, rfl, output⟩ := scanWord_sound read
    simp only [streamReduce, read, Option.getD_some, reduce, decode_encode]
    exact output.symm

theorem streamReduce_correct (input : Word) :
    (language input ↔ RawLanguage (streamReduce input)) ∧
    (language input ↔ MonadicLanguage (streamReduce input)) := by
  rw [streamReduce_eq_reduce]
  exact reduce_correct input

theorem streamReduce_length_le (input : Word) : (streamReduce input).length ≤ 80 * input.length := by
  cases parsed : unary input with
  | none => simp [streamReduce, scanWord, parsed]
  | some result =>
    obtain ⟨n, rest⟩ := result
    cases body : scan n rest.length 1 rest with
    | none => simp [streamReduce, scanWord, parsed, body]
    | some translated =>
      obtain ⟨_, _, _, _, _, len⟩ := scan_plan body
      have signatureSize : (encodeList encodeNat (Guarded.signature n)).length ≤ 7 * (n + 1) + 3 := by
        have bound := EncodingBounds.encodeList_length_le encodeNat (Guarded.signature n) 5
          (fun a h => by rw [List.eq_of_mem_replicate h]; decide)
        have count : (Guarded.signature n).length = n + 1 := by simp [Guarded.signature]
        rw [count] at bound
        omega
      have closureSize : closureWord.length = 44 := by decide
      have inputSize : input.length = n + 1 + rest.length := by
        have eq := congrArg List.length (unary_eq_some parsed)
        simp only [List.length_append, List.length_replicate, List.length_cons] at eq
        omega
      simp only [streamReduce, scanWord, parsed, body, Option.bind_eq_bind, Option.bind_some, Option.getD_some,
        List.length_append, closureSize, inputSize]
      omega

end FO2PO.Decoding.GuardedWord

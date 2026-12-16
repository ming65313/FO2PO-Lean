import FO2PO.EncodingBounds
import FO2PO.ProtectedBranchExtraction
import FO2PO.RightTransducer

/-! Read the binary encodings used in the time-complexity statements. -/
namespace FO2PO.Decoding

open Statements

abbrev Parser (α : Type) := Word → Option (α × Word)

def unary : Parser Nat
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (unary rest).map fun (n, rest) => (n + 1, rest)

@[simp] theorem unary_replicate (n : Nat) (w : Word) :
    unary (List.replicate n true ++ false :: w) = some (n, w) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, unary, ih]

theorem unary_eq_some {w rest : Word} {n : Nat} (read : unary w = some (n, rest)) :
    w = List.replicate n true ++ false :: rest := by
  induction w generalizing n rest with
  | nil => simp [unary] at read
  | cons bit w ih =>
    cases bit with
    | false =>
      have equal := Option.some.inj read
      cases equal
      rfl
    | true =>
      cases parsed : unary w with
      | none => simp [unary, parsed] at read
      | some result =>
        obtain ⟨width, tail⟩ := result
        have equal : (width + 1, tail) = (n, rest) := by simpa [unary, parsed] using read
        cases equal
        simp [List.replicate_succ, ih parsed]

theorem unary_none_eq_replicate {w : Word} (absent : unary w = none) : w = List.replicate w.length true := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | false => simp [unary] at absent
    | true =>
      cases parse : unary rest with
      | none =>
        have all := ih parse
        rw [List.length_cons, List.replicate_succ, ← all]
      | some result => simp [unary, parse] at absent

def bitsValue : Word → Nat
  | [] => 0
  | b :: bs => b.toNat * 2 ^ bs.length + bitsValue bs

private def accumBit (n : Nat) (b : Bool) : Nat := 2 * n + b.toNat

private theorem foldl_accumBit (w : Word) (initial : Nat) :
    w.foldl accumBit initial = initial * 2 ^ w.length + bitsValue w := by
  induction w generalizing initial with
  | nil => simp [bitsValue]
  | cons b w ih =>
    simp only [List.foldl_cons, ih, accumBit, bitsValue, List.length_cons, Nat.pow_succ,
      Nat.add_mul]
    ac_rfl

private theorem bitsValue_testBit (n width : Nat) :
    bitsValue ((List.range width).map fun i => n.testBit (width - 1 - i)) = n % (2 ^ width) := by
  induction width with
  | zero => simp [bitsValue, Nat.mod_one]
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have tail : (fun i => n.testBit (k + 1 - 1 - i)) ∘ Nat.succ =
        fun i => n.testBit (k - 1 - i) := by
      funext i
      simp only [Function.comp_apply]
      congr 1
      omega
    rw [tail]
    simp only [bitsValue, List.length_map, List.length_range, ih, Nat.add_sub_cancel, Nat.sub_zero,
      Nat.toNat_testBit, Nat.pow_succ, Nat.mod_mul]
    ac_rfl

def readNat : Parser Nat := fun input => do
  let (width, rest) ← unary input
  if width = 0 || width > rest.length then none
  else some ((rest.take width).foldl accumBit 0, rest.drop width)

@[simp] theorem readNat_encode (n : Nat) (w : Word) :
    readNat (encodeNat n ++ w) = some (n, w) := by
  let bs := (List.range (n.log2 + 1)).map fun i => n.testBit (n.log2 - i)
  have len : bs.length = n.log2 + 1 := by simp [bs]
  have value : bitsValue bs = n := by
    simpa only [bs, Nat.add_sub_cancel, Nat.mod_eq_of_lt Nat.lt_log2_self] using
      bitsValue_testBit n (n.log2 + 1)
  have first : (bs ++ w).take (n.log2 + 1) = bs := by simp [← len]
  have last : (bs ++ w).drop (n.log2 + 1) = w := by simp [← len]
  change readNat ((List.replicate bs.length true ++ [false] ++ bs) ++ w) = _
  simp [List.append_assoc, readNat, len, first, last, foldl_accumBit, value]

private def repeated (read : Parser α) : Nat → Parser (List α)
  | 0 => fun w => some ([], w)
  | n + 1 => fun w => do
    let (a, rest) ← read w
    let (tail, rest) ← repeated read n rest
    pure (a :: tail, rest)

private theorem repeated_flatMap (read : Parser α) (encode : α → Word) (xs : List α)
    (h : ∀ x ∈ xs, ∀ w, read (encode x ++ w) = some (x, w)) (w : Word) :
    repeated read xs.length (xs.flatMap encode ++ w) = some (xs, w) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [List.append_assoc, repeated, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private def readList (read : Parser α) : Parser (List α) := fun w => do
  let (n, rest) ← readNat w
  if n ≤ rest.length then repeated read n rest else none

private theorem flatMap_length_ge (encode : α → Word) (xs : List α)
    (h : ∀ x ∈ xs, 0 < (encode x).length) : xs.length ≤ (xs.flatMap encode).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have first := h x (List.mem_cons_self ..)
    have tail := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

private theorem readList_encode (read : Parser α) (encode : α → Word) (xs : List α)
    (h : ∀ x ∈ xs, ∀ w, read (encode x ++ w) = some (x, w))
    (width : ∀ x ∈ xs, 0 < (encode x).length) (w : Word) :
    readList read (encodeList encode xs ++ w) = some (xs, w) := by
  have fits : xs.length ≤ (xs.flatMap encode ++ w).length :=
    List.length_append .. ▸ Nat.le_trans (flatMap_length_ge encode xs width) (Nat.le_add_right ..)
  simp only [encodeList, List.append_assoc, readList, readNat_encode, Option.bind_eq_bind, Option.bind_some]
  simp only [fits, ↓reduceIte]
  exact repeated_flatMap read encode xs h w

def readIndex (k : Nat) : Parser (Fin k) := fun w => do
  let (i, rest) ← readNat w
  if h : i < k then some (⟨i, h⟩, rest) else none

@[simp] theorem readIndex_encode {k : Nat} (i : Fin k) (w : Word) :
    readIndex k (encodeNat i.val ++ w) = some (i, w) := by simp [readIndex, i.isLt]

private def two (a : Parser α) (b : Parser β) (build : α → β → γ) : Parser γ := fun w => do
  let (x, rest) ← a w
  let (y, rest) ← b rest
  pure (build x y, rest)

private def one (a : Parser α) (build : α → β) : Parser β := fun w => do
  let (x, rest) ← a w
  pure (build x, rest)

private def readClause (k : Nat) : Parser (NormalForm.Clause k) := fun w => do
  let (tag, rest) ← readNat w
  let idx := readIndex k
  let targets := readList idx
  match tag with
  | 0 => one idx .b1 rest
  | 1 => one idx .b2a rest
  | 2 => two idx idx .b2b rest
  | 3 => two idx idx .b3 rest
  | 4 => two idx idx .b4 rest
  | 5 => one idx .b5a rest
  | 6 => two idx idx .b5b rest
  | 7 => two idx targets .b6 rest
  | 8 => two idx targets .b7 rest
  | 9 => two idx targets .b8 rest
  | 10 => one targets .b9 rest
  | 11 => one targets .b10 rest
  | _ => none

@[simp] private theorem readTargets_encode {k : Nat} (xs : List (Fin k)) (w : Word) :
    readList (readIndex k) (encodeList (fun i => encodeNat i.val) xs ++ w) = some (xs, w) :=
  readList_encode _ _ xs (fun i _ => readIndex_encode i)
    (fun i _ => Nat.lt_of_lt_of_le (by decide) (EncodingBounds.encodeNat_length_ge i.val)) w

private theorem readClause_encode {k : Nat} (cl : NormalForm.Clause k) (w : Word) :
    readClause k (encodeClause cl ++ w) = some (cl, w) := by
  cases cl <;> simp [readClause, encodeClause, one, two, List.append_assoc, pure]

/-- Decode whole words and reject noncanonical encodings. -/
def normal (w : Word) : Option NormalForm.Input := do
  let (colors, rest) ← unary w
  let (clauses, rest) ← readList (readClause colors) rest
  let input : NormalForm.Input := ⟨colors, clauses⟩
  if rest.isEmpty && encodeNormal input == w then some input else none

theorem normal_encode (input : NormalForm.Input) : normal (encodeNormal input) = some input := by
  cases input with
  | mk colors clauses =>
    have parsed := readList_encode (readClause colors) encodeClause clauses (fun cl _ => readClause_encode cl)
      (fun cl _ => Nat.lt_of_lt_of_le (by decide) (EncodingBounds.encodeClause_length_ge cl)) []
    simp only [List.append_nil] at parsed
    simp [normal, encodeNormal, List.append_assoc, parsed]

theorem normal_eq_some_iff {w : Word} {input : NormalForm.Input} :
    normal w = some input ↔ encodeNormal input = w := by
  constructor
  · intro h
    unfold normal at h
    cases h₁ : unary w with
    | none => simp [h₁] at h
    | some pair =>
      obtain ⟨k, tail⟩ := pair
      simp only [h₁, Option.bind_eq_bind, Option.bind_some] at h
      cases h₂ : readList (readClause k) tail with
      | none => simp [h₂] at h
      | some pair =>
        obtain ⟨clauses, rest⟩ := pair
        simp only [h₂, Option.bind_some] at h
        split at h
        · rename_i canonical
          obtain rfl := Option.some.inj h
          exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp canonical).2
        · contradiction
  · intro h
    rw [← h, normal_encode]

def normalTest (w : Word) : Bool :=
  (normal w).any fun i =>
    (BlockCompression.reduction.branches i).any ProtectedBranchGeneration.anyAccepts

theorem normalTest_correct (w : Word) : normalTest w = true ↔ NormalLanguage w := by
  cases h : normal w with
  | none =>
    refine ⟨fun bad => by simp [normalTest, h] at bad, ?_⟩
    rintro ⟨i, enc, _⟩
    have parse := normal_eq_some_iff.mpr enc
    rw [h] at parse
    cases parse
  | some i =>
    have enc := normal_eq_some_iff.mp h
    have checked : normalTest w = true ↔ Decision.NormalSat i := by
      change ((normal w).any _) = true ↔ _
      rw [h]
      exact (BlockCompression.reduction.solve ProtectedBranchExtraction.protectedSolver).correct i
    refine checked.trans ⟨fun sat => ⟨i, enc, sat⟩, ?_⟩
    rintro ⟨j, eq, sat⟩
    exact (Option.some.inj (h.symm.trans (normal_eq_some_iff.mpr eq))).symm ▸ sat

def readVar : Parser Var
  | [] => none
  | false :: w => some (.x, w)
  | true :: w => some (.y, w)

@[simp] theorem readVar_encode (v : Var) (w : Word) :
    readVar (encodeVar v ++ w) = some (v, w) := by cases v <;> rfl

private def readArgs : (n : Nat) → Parser (Fin n → Var)
  | 0 => fun w => some (Fin.elim0, w)
  | n + 1 => two readVar (readArgs n) (fun a f => Fin.cases a f)

private theorem readArgs_encode {n : Nat} (args : Fin n → Var) (w : Word) :
    readArgs n ((List.finRange n).flatMap (fun j => encodeVar (args j)) ++ w) = some (args, w) := by
  induction n with
  | zero =>
    have he : args = Fin.elim0 := funext fun i => Fin.elim0 i
    subst args
    rfl
  | succ n ih =>
    have he : (Fin.cases (args 0) (fun i => args i.succ)) = args := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    simp [readArgs, List.finRange_succ, List.flatMap_map, List.append_assoc, two, ih, he]

private def readFormula (σ : Signature) : Nat → Parser (Formula σ)
  | 0 => fun _ => none
  | fuel + 1 => fun w => do
    let (tag, rest) ← readNat w
    match tag with
    | 0 => some (.falsum, rest)
    | 1 => two readVar readVar .eq rest
    | 2 => two readVar readVar .lt rest
    | 3 => do
      let (r, rest) ← readIndex σ.length rest
      if σ.get r ≤ rest.length then one (readArgs (σ.get r)) (.rel r) rest else none
    | 4 => one (readFormula σ fuel) .neg rest
    | 5 => two (readFormula σ fuel) (readFormula σ fuel) .and rest
    | 6 => two readVar (readFormula σ fuel) .ex rest
    | _ => none

private theorem readFormula_encode {σ : Signature} (p : Formula σ) (fuel : Nat) (w : Word)
    (h : p.nodes ≤ fuel) : readFormula σ fuel (encodeFormula p ++ w) = some (p, w) := by
  induction p generalizing fuel w with
  | falsum => cases fuel <;> simp_all [Formula.nodes, readFormula, encodeFormula]
  | eq a b => cases fuel <;> simp_all [Formula.nodes, readFormula, encodeFormula, two, List.append_assoc]
  | lt a b => cases fuel <;> simp_all [Formula.nodes, readFormula, encodeFormula, two, List.append_assoc]
  | rel r args =>
    have fits : σ.get r ≤ ((List.finRange (σ.get r)).flatMap (fun i => encodeVar (args i)) ++ w).length := by
      have width := flatMap_length_ge (fun i => encodeVar (args i)) (List.finRange (σ.get r))
        (fun i _ => by cases args i <;> decide)
      simpa using Nat.le_trans width (Nat.le_add_right _ w.length)
    cases fuel <;> simp_all [Formula.nodes, readFormula, encodeFormula, one, List.append_assoc, readArgs_encode]
  | neg p ih =>
    cases fuel with
    | zero => simp [Formula.nodes] at h
    | succ f =>
      have enough : p.nodes ≤ f := by simp [Formula.nodes] at h; omega
      simp [readFormula, encodeFormula, one, List.append_assoc, ih f w enough]
  | and p q ip iq =>
    cases fuel with
    | zero => simp [Formula.nodes] at h
    | succ f =>
      have hp : p.nodes ≤ f := by simp [Formula.nodes] at h; omega
      have hq : q.nodes ≤ f := by simp [Formula.nodes] at h; omega
      simp [readFormula, encodeFormula, two, List.append_assoc, ip f (encodeFormula q ++ w) hp, iq f w hq]
  | ex v p ih =>
    cases fuel with
    | zero => simp [Formula.nodes] at h
    | succ f =>
      have enough : p.nodes ≤ f := by simp [Formula.nodes] at h; omega
      simp [readFormula, encodeFormula, two, List.append_assoc, ih f w enough]

def raw (w : Word) : Option Decision.Input := do
  let (σ, rest) ← readList readNat w
  let (p, rest) ← readFormula σ rest.length rest
  if closed : p.free .x = false ∧ p.free .y = false then
    let input : Decision.Input := ⟨σ, ⟨p, closed⟩⟩
    if rest.isEmpty && encodeInput input == w then some input else none
  else none

theorem raw_encode (input : Decision.Input) : raw (encodeInput input) = some input := by
  obtain ⟨σ, p, closed⟩ := input
  have parsed := readList_encode readNat encodeNat σ (fun n _ => readNat_encode n)
    (fun n _ => Nat.lt_of_lt_of_le (by decide) (EncodingBounds.encodeNat_length_ge n)) (encodeFormula p)
  have formula := readFormula_encode p (encodeFormula p).length [] (EncodingBounds.encodeFormula_length_ge_nodes p)
  simp only [List.append_nil] at formula
  simp [raw, encodeInput, parsed, formula, closed]

theorem raw_eq_some_iff {w : Word} {input : Decision.Input} :
    raw w = some input ↔ encodeInput input = w := by
  constructor
  · intro h
    unfold raw at h
    cases sig : readList readNat w with
    | none => simp [sig] at h
    | some pair =>
      obtain ⟨σ, tail⟩ := pair
      simp only [sig, Option.bind_eq_bind, Option.bind_some] at h
      cases expr : readFormula σ tail.length tail with
      | none => simp [expr] at h
      | some pair =>
        obtain ⟨p, rest⟩ := pair
        simp only [expr, Option.bind_some] at h
        split at h
        · split at h
          · rename_i canonical
            obtain rfl := Option.some.inj h
            exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp canonical).2
          · contradiction
        · contradiction
  · intro h
    rw [← h, raw_encode]

def rawTest (w : Word) : Bool := (raw w).any ProtectedBranchExtraction.solver.test

theorem rawTest_correct (w : Word) : rawTest w = true ↔ RawLanguage w := by
  cases h : raw w with
  | none =>
    refine ⟨fun bad => by simp [rawTest, h] at bad, ?_⟩
    rintro ⟨i, enc, _⟩
    have parse := raw_eq_some_iff.mpr enc
    rw [h] at parse
    cases parse
  | some i =>
    have enc := raw_eq_some_iff.mp h
    have checked : rawTest w = true ↔ Decision.Sat i := by
      change ((raw w).any _) = true ↔ _
      rw [h]
      exact ProtectedBranchExtraction.solver.correct i
    refine checked.trans ⟨fun sat => ⟨i, enc, sat⟩, ?_⟩
    rintro ⟨j, eq, sat⟩
    exact (Option.some.inj (h.symm.trans (raw_eq_some_iff.mpr eq))).symm ▸ sat

def monadicTest (w : Word) : Bool := (raw w).any fun i =>
  i.1.all (· == 1) && ProtectedBranchExtraction.solver.test i

theorem monadicTest_correct (w : Word) : monadicTest w = true ↔ MonadicLanguage w := by
  cases h : raw w with
  | none =>
    refine ⟨fun bad => by simp [monadicTest, h] at bad, ?_⟩
    rintro ⟨i, enc, _, _⟩
    have parse := raw_eq_some_iff.mpr enc
    rw [h] at parse
    cases parse
  | some i =>
    have enc := raw_eq_some_iff.mp h
    have checked : monadicTest w = true ↔ (∀ a ∈ i.1, a = 1) ∧ Decision.Sat i := by
      simp only [monadicTest, h, Option.any, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
        ProtectedBranchExtraction.solver.correct]
    refine checked.trans ⟨fun ⟨monadic, sat⟩ => ⟨i, enc, monadic, sat⟩, ?_⟩
    rintro ⟨j, eq, monadic, sat⟩
    have same := Option.some.inj (h.symm.trans (raw_eq_some_iff.mpr eq))
    subst j
    exact ⟨monadic, sat⟩

namespace EncodedSuccessor

private def carryState (carry : Bool) : Fin 2 := if carry then 1 else 0

/-- Increment a fixed-width binary payload, returning any carry in the halting bit. -/
def transducer : RightTransducer 2 where
  start := carryState true
  emit q b :=
    let carry := q == carryState true
    (carryState (carry && b), [b != carry])
  accept q := q == carryState true
  width := 1
  emit_le _ _ := by simp

private def increment (carry : Bool) : Word → Bool × Word
  | [] => (carry, [])
  | b :: bs =>
    let (overflow, digits) := increment (carry && b) bs
    (overflow, digits ++ [b != carry])

private theorem runFrom_increment (carry : Bool) (w acc : Word) :
    transducer.runFrom w (carryState carry) acc =
      ((increment carry w).1, (increment carry w).2 ++ acc) := by
  induction w generalizing carry acc with
  | nil => cases carry <;> rfl
  | cons b bs ih =>
    have step : transducer.emit (carryState carry) b = (carryState (carry && b), [b != carry]) := by
      cases carry <;> rfl
    simp only [RightTransducer.runFrom, step, increment]
    rw [ih]
    cases increment (carry && b) bs
    simp [List.append_assoc]

theorem bitsValue_snoc (w : Word) (b : Bool) :
    bitsValue (w ++ [b]) = 2 * bitsValue w + b.toNat := by
  induction w with
  | nil => cases b <;> rfl
  | cons a as ih =>
    simp only [List.cons_append, bitsValue, List.length_append, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.pow_succ, ih]
    have place : a.toNat * (2 ^ as.length * 2) = 2 * (a.toNat * 2 ^ as.length) := by ac_rfl
    rw [place]
    omega

private theorem increment_spec (carry : Bool) (w : Word) :
    (increment carry w).2.length = w.length ∧
    bitsValue (increment carry w).2 + (increment carry w).1.toNat * 2 ^ w.length =
      bitsValue w.reverse + carry.toNat := by
  induction w generalizing carry with
  | nil => simp [increment, bitsValue]
  | cons b bs ih =>
    obtain ⟨len, value⟩ := ih (carry && b)
    have place : (increment (carry && b) bs).1.toNat * (2 ^ bs.length * 2) =
        2 * ((increment (carry && b) bs).1.toNat * 2 ^ bs.length) := by ac_rfl
    have spec (low : Bool) (c : Bool) : (low != c).toNat + 2 * (c && low).toNat = low.toNat + c.toNat := by
      cases low <;> cases c <;> decide
    generalize result : increment (carry && b) bs = p at len value place ⊢
    obtain ⟨overflow, digits⟩ := p
    change digits.length = bs.length at len
    change bitsValue digits + overflow.toNat * 2 ^ bs.length = bitsValue bs.reverse + (carry && b).toNat at value
    simp only [increment, result, List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      List.reverse_cons, bitsValue_snoc, Nat.pow_succ, place]
    have low := spec b carry
    omega

theorem transducer_spec (w : Word) :
    (transducer.run w).2.length = w.length ∧
    bitsValue (transducer.run w).2 + (transducer.run w).1.toNat * 2 ^ w.length = bitsValue w + 1 := by
  have spec := increment_spec true w.reverse
  simpa [RightTransducer.run, show transducer.start = carryState true from rfl, runFrom_increment] using spec

private theorem bitsValue_lt (w : Word) : bitsValue w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp [bitsValue, Nat.pow_succ] <;> omega

private theorem bitsValue_inj {a b : Word} (lengths : a.length = b.length)
    (value : bitsValue a = bitsValue b) : a = b := by
  induction a generalizing b with
  | nil => exact (List.length_eq_zero_iff.mp lengths.symm).symm
  | cons x xs ih =>
    cases b with
    | nil => simp at lengths
    | cons y ys =>
      have len : xs.length = ys.length := by simpa using lengths
      have upper := bitsValue_lt xs
      have upper' := bitsValue_lt ys
      rw [← len] at upper'
      simp only [bitsValue, ← len] at value
      have sameHead : x = y := by cases x <;> cases y <;> simp [Bool.toNat] at value ⊢ <;> omega
      subst y
      have sameTail := ih len (by omega)
      rw [sameTail]

/-- The big-endian bit payload in the project's self-delimiting numeral. -/
def payload (k : Nat) : Word := (List.range (k.log2 + 1)).map fun i => k.testBit (k.log2 - i)

def pack (digits : Word) : Word := List.replicate digits.length true ++ [false] ++ digits

theorem encodeNat_eq (k : Nat) : encodeNat k = pack (payload k) := rfl

@[simp] theorem payload_length (k : Nat) : (payload k).length = k.log2 + 1 := by simp [payload]

theorem payload_value (k : Nat) : bitsValue (payload k) = k := by
  simpa only [payload, Nat.add_sub_cancel, Nat.mod_eq_of_lt Nat.lt_log2_self] using
    bitsValue_testBit k (k.log2 + 1)

/-- Zero has the one-bit payload `0`. Every positive numeral starts with `1`. -/
theorem payload_shape (k : Nat) : payload k = [false] ∨ ∃ tail, payload k = true :: tail := by
  by_cases zero : k = 0
  · subst k; exact Or.inl rfl
  · right
    have bounds := (Nat.log2_eq_iff zero).mp (show k.log2 = k.log2 from rfl)
    have bit : k.testBit k.log2 = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt bounds.1 bounds.2
    rw [payload, List.range_succ_eq_map, List.map_cons, Nat.sub_zero, bit]
    exact ⟨_, rfl⟩

theorem payload_of_leading_one (tail : Word) : payload (bitsValue (true :: tail)) = true :: tail := by
  let value := bitsValue (true :: tail)
  have positive : value ≠ 0 := by
    have lower := Nat.two_pow_pos tail.length
    simp only [value, bitsValue, Bool.toNat_true, Nat.one_mul]
    omega
  have log : value.log2 = tail.length := by
    apply (Nat.log2_eq_iff positive).mpr
    have upper := bitsValue_lt (true :: tail)
    exact ⟨by simp [value, bitsValue], upper⟩
  apply bitsValue_inj
  · simp [log, value]
  · exact payload_value _

theorem exists_payload_iff (bs : Word) : (∃ k, payload k = bs) ↔ bs = [false] ∨ ∃ tail, bs = true :: tail := by
  constructor
  · rintro ⟨k, rfl⟩
    exact payload_shape k
  · rintro (rfl | ⟨tail, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨_, payload_of_leading_one tail⟩

def withCarry (carry : Bool) (out : Word) : Word := if carry then true :: out else out

theorem payload_succ (k : Nat) :
    payload (k + 1) = withCarry (transducer.run (payload k)).1 (transducer.run (payload k)).2 := by
  obtain ⟨len, value⟩ := transducer_spec (payload k)
  generalize result : transducer.run (payload k) = p at len value ⊢
  obtain ⟨overflow, out⟩ := p
  rw [payload_length] at len value
  rw [payload_value] at value
  have upper := Nat.lt_log2_self (n := k)
  have lower : 2 ^ k.log2 ≤ k + 1 := by
    by_cases zero : k = 0
    · subst k; decide
    · exact Nat.le_trans ((Nat.log2_eq_iff zero).mp rfl).1 (Nat.le_succ _)
  cases overflow with
  | false =>
    simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at value
    have fit := bitsValue_lt out
    rw [len, value] at fit
    have same := (Nat.log2_eq_iff (by omega : k + 1 ≠ 0)).mpr ⟨lower, fit⟩
    exact bitsValue_inj (by simpa [withCarry, same] using len.symm) (by rw [payload_value]; exact value.symm)
  | true =>
    simp only [Bool.toNat_true, Nat.one_mul] at value
    have power : k + 1 = 2 ^ (k.log2 + 1) := by omega
    have width : (k + 1).log2 = k.log2 + 1 := by rw [power, Nat.log2_two_pow]
    apply bitsValue_inj
    · simp [withCarry, len, width]
    · simpa [payload_value, withCarry, bitsValue, len, Nat.add_comm] using value.symm

theorem encodeNat_succ_length_le (k : Nat) : (encodeNat (k + 1)).length ≤ (encodeNat k).length + 2 := by
  have same := (transducer_spec (payload k)).1
  rw [encodeNat_eq (k + 1), encodeNat_eq k, payload_succ]
  cases (transducer.run (payload k)).1 <;> simp [pack, withCarry, same] <;> omega

private theorem increment_clear (w : Word) : increment false w = (false, w.reverse) := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [increment, ih, List.reverse_cons]

private theorem increment_ones (count : Nat) (rest : Word) :
    increment true (List.replicate count true ++ rest) =
      ((increment true rest).1, (increment true rest).2 ++ List.replicate count false) := by
  induction count with
  | zero => simp
  | succ count ih =>
    simp only [List.replicate_succ, List.cons_append, increment, Bool.true_and, ih]
    cases increment true rest
    simp [← List.replicate_succ', List.append_assoc, List.replicate_succ]

theorem payload_succ_of_zero {k : Nat} {front : Word} {count : Nat}
    (shape : payload k = front ++ false :: List.replicate count true) :
    payload (k + 1) = front ++ true :: List.replicate count false := by
  rw [payload_succ]
  simp [RightTransducer.run, show transducer.start = carryState true from rfl, runFrom_increment, shape,
    List.reverse_append, List.reverse_cons, increment_ones, increment, increment_clear, withCarry, List.append_assoc]

theorem payload_succ_of_ones {k count : Nat} (shape : payload k = List.replicate count true) :
    payload (k + 1) = true :: List.replicate count false := by
  rw [payload_succ]
  have carry := increment_ones count []
  simp only [List.append_nil, increment, List.nil_append] at carry
  simp [RightTransducer.run, show transducer.start = carryState true from rfl, runFrom_increment, shape,
    carry, withCarry]

/-- Write the entire incremented payload, including its new leading bit on overflow. -/
def successorMachine : Machine := transducer.machine.seqWhen (Machine.prependBit true) id

def successorTime (size : Nat) : Nat := transducer.time size + 3

theorem successorTime_quadratic (size : Nat) : successorTime size ≤ 22 * (size + 2) ^ 2 := by
  have base : transducer.time size ≤ 21 * (size + 2) ^ 2 := transducer.time_quadratic size
  have square : 3 ≤ (size + 2) ^ 2 :=
    Nat.le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_left (by omega) 2)
  unfold successorTime
  omega

theorem successorMachine_payload (k : Nat) :
    ∃ carry out, successorMachine.run (successorTime (payload k).length) (payload k) = some (carry, out) ∧
      out.SameContents (Tape.input (payload (k + 1))) := by
  obtain ⟨out, run, contents⟩ := transducer.machine_run (payload k)
  cases overflow : (transducer.run (payload k)).1 with
  | false =>
    rw [overflow] at run
    have stops := transducer.machine.seqWhen_stop (Machine.prependBit true) id run rfl
    exact ⟨false, out, successorMachine.run_mono (by unfold successorTime; omega) stops,
      by simpa [payload_succ k, overflow, withCarry] using contents⟩
  | true =>
    rw [overflow] at run
    obtain ⟨prefixed, prefixRun, prefixRead⟩ := Machine.prependBit_run true (transducer.run (payload k)).2
    obtain ⟨actual, prefixRun, same⟩ := (Machine.prependBit true).runFrom_sameContents contents.symm prefixRun
    have passes := transducer.machine.seqWhen_continue (Machine.prependBit true) id run rfl prefixRun
    exact ⟨true, actual, passes, by simpa [payload_succ k, overflow, withCarry] using same.symm.trans prefixRead⟩

theorem successorMachine_encodeNat (k : Nat) :
    ∃ carry out, successorMachine.run (successorTime (payload k).length) (payload k) = some (carry, out) ∧
      pack out.output = encodeNat (k + 1) := by
  obtain ⟨carry, out, run, contents⟩ := successorMachine_payload k
  exact ⟨carry, out, run, by rw [contents.output_eq, Tape.input_output, encodeNat_eq]⟩

end EncodedSuccessor

namespace GuardedWord

/-- The prefix encoding of guarded syntax, following the signature size. -/
def encodeSyntax : Guarded.Guarded n → Word
  | .falsum => encodeNat 0
  | .atom p v => encodeNat 1 ++ encodeNat p.val ++ encodeVar v
  | .neg p => encodeNat 2 ++ encodeSyntax p
  | .and p q => encodeNat 3 ++ encodeSyntax p ++ encodeSyntax q
  | .some v p => encodeNat 4 ++ encodeVar v ++ encodeSyntax p
  | .diagonal v p => encodeNat 5 ++ encodeVar v ++ encodeSyntax p
  | .move v forward p => encodeNat 6 ++ encodeVar v ++ [forward] ++ encodeSyntax p
  | .pair p => encodeNat 7 ++ encodeSyntax p

theorem translated_atom_encoding (p : Fin n) (v : Var) :
    encodeFormula (Guarded.translate (.atom p v)) = encodeNat 3 ++ encodeNat (p.val + 1) ++ encodeVar v := by
  have index : p.val + 1 < (Guarded.signature n).length := by
    simp only [Guarded.signature, List.length_replicate]
    exact Nat.succ_lt_succ p.isLt
  have arity : (Guarded.signature n)[p.val + 1]'index = 1 := by
    exact List.getElem_replicate index
  change encodeNat 3 ++ encodeNat (p.val + 1) ++
    (List.finRange ((Guarded.signature n)[p.val + 1]'index)).flatMap (fun _ => encodeVar v) = _
  have singleton : List.finRange 1 = [0] := by decide
  rw [arity, singleton]
  simp

/-- Explicit unary count of the available predicate symbols followed by the syntax. -/
def encode (n : Nat) (p : Guarded.Guarded n) : Word :=
  List.replicate n true ++ false :: encodeSyntax p

theorem nodes_le (p : Guarded.Guarded n) : Guarded.nodes p ≤ (encodeSyntax p).length := by
  induction p <;> simp only [Guarded.nodes, encodeSyntax, List.length_append, List.length_cons,
    List.length_nil, EncodingBounds.encodeNat_length] <;> omega

/-- The binary spelling of a guarded node costs at most a linear factor in
the declared vocabulary size. -/
theorem encodeSyntax_length_le (p : Guarded.Guarded n) : (encodeSyntax p).length ≤ (2 * n + 9) * Guarded.nodes p := by
  have varLength (v : Var) : (encodeVar v).length = 1 := by cases v <;> rfl
  have smallTags : ∀ k : Fin 8, (encodeNat k.val).length ≤ 7 := by decide
  have tag (k : Nat) (h : k < 8) : (encodeNat k).length ≤ 7 := smallTags ⟨k, h⟩
  have k₀ := tag 0 (by decide)
  have k₂ := tag 2 (by decide)
  have k₃ := tag 3 (by decide)
  have k₄ := tag 4 (by decide)
  have k₅ := tag 5 (by decide)
  have k₆ := tag 6 (by decide)
  have k₇ := tag 7 (by decide)
  induction p with
  | atom p v =>
    have index := EncodingBounds.encodeNat_length_le p.val
    have smaller := p.isLt
    have atomTag : (encodeNat 1).length = 3 := rfl
    simp only [encodeSyntax, Guarded.nodes, List.length_append, varLength, Nat.mul_one, atomTag]
    omega
  | _ =>
    simp only [encodeSyntax, Guarded.nodes, List.length_append, List.length_cons, List.length_nil,
      varLength, Nat.mul_add, Nat.mul_one]
    omega

theorem encode_length_le (p : Guarded.Guarded n) : (encode n p).length ≤ n + 1 + (2 * n + 9) * Guarded.nodes p := by
  have body := encodeSyntax_length_le p
  simp only [encode, List.length_append, List.length_replicate, List.length_cons]
  omega

private def readBit : Parser Bool
  | [] => none
  | b :: w => some (b, w)

private def readSyntax (n : Nat) : Nat → Parser (Guarded.Guarded n)
  | 0 => fun _ => none
  | fuel + 1 => fun w => do
    let (tag, rest) ← readNat w
    match tag with
    | 0 => some (.falsum, rest)
    | 1 => two (readIndex n) readVar .atom rest
    | 2 => one (readSyntax n fuel) .neg rest
    | 3 => two (readSyntax n fuel) (readSyntax n fuel) .and rest
    | 4 => two readVar (readSyntax n fuel) .some rest
    | 5 => two readVar (readSyntax n fuel) .diagonal rest
    | 6 => two (two readVar readBit Prod.mk) (readSyntax n fuel) (fun (v, forward) => .move v forward) rest
    | 7 => one (readSyntax n fuel) .pair rest
    | _ => none

private theorem readSyntax_encode (p : Guarded.Guarded n) (fuel : Nat) (w : Word)
    (h : Guarded.nodes p ≤ fuel) : readSyntax n fuel (encodeSyntax p ++ w) = some (p, w) := by
  induction p generalizing fuel w with
  | falsum | atom => cases fuel <;> simp_all [Guarded.nodes, readSyntax, encodeSyntax, two, List.append_assoc]
  | neg p ih | pair p ih | some _ p ih | diagonal _ p ih | move _ _ p ih =>
    cases fuel with
    | zero => simp [Guarded.nodes] at h
    | succ k =>
      have enough : Guarded.nodes p ≤ k := by simp only [Guarded.nodes] at h; omega
      simp [readSyntax, encodeSyntax, one, two, readBit, List.append_assoc, ih k w enough]
  | and p q ip iq =>
    cases fuel with
    | zero => simp [Guarded.nodes] at h
    | succ k =>
      have hp : Guarded.nodes p ≤ k := by simp only [Guarded.nodes] at h; omega
      have hq : Guarded.nodes q ≤ k := by simp only [Guarded.nodes] at h; omega
      simp [readSyntax, encodeSyntax, two, List.append_assoc, ip k (encodeSyntax q ++ w) hp, iq k w hq]

def decode (w : Word) : Option ((n : Nat) × Guarded.Guarded n) := do
  let (n, rest) ← unary w
  let (p, tail) ← readSyntax n rest.length rest
  if tail.isEmpty && encode n p == w then some ⟨n, p⟩ else none

@[simp] theorem decode_encode (n : Nat) (p : Guarded.Guarded n) : decode (encode n p) = some ⟨n, p⟩ := by
  have parsed := readSyntax_encode p (encodeSyntax p).length [] (nodes_le p)
  simp only [List.append_nil] at parsed
  change decode (List.replicate n true ++ false :: encodeSyntax p) = _
  simp [decode, unary_replicate, parsed, encode]

theorem decode_eq_some_iff {w : Word} {n : Nat} {p : Guarded.Guarded n} :
    decode w = some ⟨n, p⟩ ↔ encode n p = w := by
  constructor
  · intro h
    unfold decode at h
    cases h₁ : unary w with
    | none => simp [h₁] at h
    | some result =>
      obtain ⟨m, rest⟩ := result
      simp only [h₁, Option.bind_eq_bind, Option.bind_some] at h
      cases h₂ : readSyntax m rest.length rest with
      | none => simp [h₂] at h
      | some result =>
        obtain ⟨q, tail⟩ := result
        simp only [h₂, Option.bind_some] at h
        split at h
        · rename_i canonical
          have same := Option.some.inj h
          cases same
          exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp canonical).2
        · contradiction
  · rintro rfl
    exact decode_encode n p

def language (w : Word) : Prop :=
  ∃ (n : Nat) (p : Guarded.Guarded n), encode n p = w ∧ Guarded.Satisfiable.{0} p

private def translated {n : Nat} (p : Guarded.Guarded n) : Decision.Input :=
  ⟨Guarded.signature n, Guarded.sentence p⟩

/-- On malformed source words, produce the empty word, which has no target parse. -/
def reduce (w : Word) : Word :=
  match decode w with
  | none => []
  | some ⟨_, p⟩ => encodeInput (translated p)

theorem reduce_length_le (w : Word) : (reduce w).length ≤ Complexity.poly 7 w.length := by
  cases h : decode w with
  | none => simp [reduce, h]
  | some result =>
    obtain ⟨n, p⟩ := result
    have eq := decode_eq_some_iff.mp h
    have size : n + Guarded.nodes p ≤ w.length := by
      rw [← eq]
      simp only [encode, List.length_append, List.length_replicate, List.length_cons]
      have := nodes_le p
      omega
    simp only [reduce, h]
    exact Nat.le_trans (EncodingBounds.guarded_encodeInput_poly p).2.2 (Complexity.poly_mono 7 size)

theorem reduce_correct (w : Word) :
    (language w ↔ RawLanguage (reduce w)) ∧ (language w ↔ MonadicLanguage (reduce w)) := by
  cases h : decode w with
  | none =>
    have absent : ¬ language w := by
      rintro ⟨n, p, eq, _⟩
      have parsed := decode_eq_some_iff.mpr eq
      rw [h] at parsed
      cases parsed
    have empty : ¬ RawLanguage [] := by
      rintro ⟨input, eq, _⟩
      have parsed := raw_eq_some_iff.mpr eq
      change none = some input at parsed
      cases parsed
    exact ⟨by simpa [reduce, h] using iff_of_false absent empty,
      by simpa [reduce, h] using iff_of_false absent (fun ⟨i, eq, _, sat⟩ => empty ⟨i, eq, sat⟩)⟩
  | some result =>
    obtain ⟨n, p⟩ := result
    have source : language w ↔ Guarded.Satisfiable.{0} p := by
      refine ⟨?_, fun sat => ⟨n, p, decode_eq_some_iff.mp h, sat⟩⟩
      rintro ⟨m, q, eq, sat⟩
      have same := Option.some.inj (h.symm.trans (decode_eq_some_iff.mpr eq))
      cases same
      exact sat
    have encoded : reduce w = encodeInput (translated p) := by simp [reduce, h]
    obtain ⟨monadic, sat, _⟩ := EncodingBounds.guarded_encodeInput_poly p
    have sound : RawLanguage (reduce w) → Decision.Sat (translated p) := by
      rintro ⟨i, eq, hs⟩
      have same := Option.some.inj ((raw_encode (translated p)).symm.trans
        (raw_eq_some_iff.mpr (eq.trans encoded)))
      subst i
      exact hs
    constructor
    · exact source.trans (sat.trans ⟨fun hs => ⟨_, encoded.symm, hs⟩, sound⟩)
    · exact source.trans (sat.trans ⟨fun hs => ⟨_, encoded.symm, monadic, hs⟩, by
        rintro ⟨i, eq, _, hs⟩
        exact sound ⟨i, eq, hs⟩⟩)

end GuardedWord

end FO2PO.Decoding

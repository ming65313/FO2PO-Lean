import FO2PO.GuardedFormulaSuccessor

/-! The program fixes the order and shape of the computation clauses. The
runtime width is needed only for named predicates and address formulae. -/
namespace FO2PO.Decoding.GuardedWord.FormulaRuleSyntax

open FO2PO.Statements
open FO2PO.Guarded
open FO2PO.Guarded.Alternation
open FormulaComparison FormulaInitialClause FormulaSuccessor

inductive Instruction where
  | literal (word : Word)
  | taggedAtom (v : Var) (offset : Nat)
  | endpoint (v : Var) (last : Bool)
  | equality (u v : Var)
  | successor (u v : Var)

def Instruction.code (width : Nat) : Instruction → Word
  | .literal word => word
  | .taggedAtom v i => atomCode v (width + i)
  | .endpoint v last => comparisonBits v 0 (List.replicate width last) true
  | .equality u v => equalityCode u v (List.range' 0 width)
  | .successor u v => successorCode u v (List.range' 0 width)

abbrev Plan := List Instruction

def planCode (width : Nat) (plan : Plan) : Word := plan.flatMap (Instruction.code width)

private def unary (op : Operator) (p : Plan) : Plan := .literal op.source :: p
private def join (p q : Plan) : Plan := .literal Operator.and.source :: p ++ q
private def neg (p : Plan) : Plan := unary .neg p
private def truth : Plan := unary .neg [.literal Operator.falsum.source]
private def either (p q : Plan) : Plan := neg (join (neg p) (neg q))
private def atom (i : Nat) (v : Var) : Plan := [.taggedAtom v i]
private def endpoint (v : Var) (last : Bool) : Plan := [.endpoint v last]
private def sameAddress (u v : Var) : Plan := [.equality u v]
private def successive (u v : Var) : Plan := [.successor u v]

private theorem code_unary (width : Nat) (op : Operator) (p : Plan) :
    planCode width (unary op p) = op.source ++ planCode width p := rfl

private theorem code_join (width : Nat) (p q : Plan) :
    planCode width (join p q) = Operator.and.source ++ planCode width p ++ planCode width q := by
  simp [planCode, join, Instruction.code, List.append_assoc]

private theorem code_atom (width i : Nat) (v : Var) :
    planCode width (atom i v) = atomCode v (width + i) := by
  simp [planCode, atom, Instruction.code]

private theorem code_truth (width : Nat) :
    planCode width truth = encodeSyntax (always : Guarded n) := by
  simp [planCode, truth, unary, Instruction.code, Operator.source, always, encodeSyntax]

private theorem code_endpoint (width states symbols : Nat) (v : Var) (last : Bool) :
    planCode width (endpoint v last) =
      encodeSyntax (Addresses.equalTo v (addressTags width states symbols)
        (Addresses.endAddress last (addressTags width states symbols))) := by
  have count : (addressTags width states symbols).length = width := by simp [addressTags]
  have body := comparisonBits_eq v (addressTags width states symbols) 0
    (Addresses.endAddress last (addressTags width states symbols)) (FormulaInputCell.addressTags_numbered _ _ _)
  rw [count] at body
  cases last
  · simpa [planCode, endpoint, Instruction.code, Addresses.endAddress, addressDigits_zero, highAddress_zero]
      using body
  · simpa [planCode, endpoint, Instruction.code, Addresses.endAddress, count, (last_address width).1,
      (last_address width).2] using body

private theorem code_equality (width states symbols : Nat) (u v : Var) :
    planCode width (sameAddress u v) = encodeSyntax (Addresses.equal u v (addressTags width states symbols)) := by
  have indices : (addressTags width states symbols).map Fin.val = List.range' 0 width := by
    apply List.ext_getElem
    · simp [addressTags]
    · intro i h₁ h₂
      rw [List.getElem_map, List.getElem_range']
      simpa only [Nat.one_mul] using FormulaInputCell.addressTags_numbered width states symbols i (by simpa using h₁)
  simpa [planCode, sameAddress, Instruction.code, indices] using equalityCode_eq u v (addressTags width states symbols)

private theorem code_successor (width states symbols : Nat) (u v : Var) :
    planCode width (successive u v) = encodeSyntax (Addresses.successor u v (addressTags width states symbols)) := by
  simpa [planCode, successive, Instruction.code] using successorCode_addressTags u v width states symbols

private def row (level : Fin 4) (side : Bool) : Nat := 2 * level.val + side.toNat
private def state (q : Fin states) : Nat := 10 + q.val
private def symbol (states : Nat) (a : Fin symbols) : Nat := 10 + states + a.val

private theorem row_number (width states symbols : Nat) (level : Fin 4) (side : Bool) :
    (rowTag width states symbols level side).val = width + row level side := by
  change width + 2 * level.val + side.toNat = width + (2 * level.val + side.toNat)
  omega

private theorem state_number (width symbols : Nat) (q : Fin states) :
    (stateTag width symbols q).val = width + state q := by
  change width + 10 + q.val = width + (10 + q.val)
  omega

private theorem symbol_number (width states : Nat) (a : Fin symbols) :
    (symbolTag width states a).val = width + symbol states a := by
  change width + 10 + states + a.val = width + (10 + states + a.val)
  omega

private def root : Plan := neg (unary (.some .x) (join (atom 8 .x) (neg (atom 0 .x))))

private def reject (P : Program states symbols) (q : Fin states) : Plan :=
  if P.kind q = .reject then neg (unary (.some .x) (atom (state q) .x)) else truth

private def walk (forward : Bool) (label : Nat) : Plan :=
  neg (unary (.some .x) (join (atom label .x) (join (neg (endpoint .x forward))
    (neg (unary (.move .x forward) (join (atom label .y)
      (if forward then successive .y .x else successive .x .y)))))))

private def links (forward : Bool) (parent child₀ child₁ : Nat) : Plan :=
  let child := fun label => unary (.move .x forward) (join (atom label .y) (endpoint .y (!forward)))
  neg (unary (.some .x)
    (join (atom parent .x) (join (endpoint .x forward) (neg (join (child child₀) (child child₁))))))

private def uniqueHead (label : Nat) : Plan :=
  neg (unary .pair (join (atom label .x) (join (atom label .y) (join (atom 9 .x) (atom 9 .y)))))

private def copy (forward : Bool) (parent child value : Nat) : Plan :=
  let u : Var := if forward then .x else .y
  let v := Var.other u
  let p := atom value u
  let q := atom value v
  neg (unary .pair (join (atom parent u) (join (atom child v) (join (neg (atom 9 u))
    (join (sameAddress u v) (neg (either (join p q) (join (neg p) (neg q)))))))))

private def moveHead (dir : Direction) (label target : Nat) (v : Var) : Plan :=
  let other := Var.other v
  let head := fun site => join (atom 9 site) (atom target site)
  match dir with
  | .stay => head v
  | .left => neg (unary (.move v false) (join (atom label other)
      (join (successive v other) (neg (head other)))))
  | .right => neg (unary (.move v true) (join (atom label other)
      (join (successive other v) (neg (head other)))))

private def canMove (dir : Direction) (v : Var) : Plan :=
  match dir with
  | .stay => truth
  | .left => neg (endpoint v false)
  | .right => neg (endpoint v true)

private def action (label : Nat) (v : Var) (a : Action states symbols) : Plan :=
  join (atom (symbol states a.write) v) (join (canMove a.direction v) (moveHead a.direction label (state a.next) v))

private def choices (label : Nat) (v : Var) : List (Action states symbols) → Plan
  | [] => [.literal Operator.falsum.source]
  | a :: more => either (action label v a) (choices label v more)

private def transition (forward : Bool) (parent child state value : Nat)
    (actions : List (Action states symbols)) : Plan :=
  let u : Var := if forward then .x else .y
  let v := Var.other u
  neg (unary .pair (join (atom parent u) (join (atom child v) (join (atom 9 u)
    (join (atom state u) (join (atom value u) (join (sameAddress u v) (neg (choices child v actions)))))))))

private def localStep (P : Program states symbols) (forward : Bool) (parent child : Nat) (side : Bool)
    (q : Fin states) (a : Fin symbols) : Plan :=
  match chosenActions P q a side with
  | none => truth
  | some actions => transition forward parent child (state q) (symbol states a) actions

private def conjoin : List Plan → Plan
  | [] => truth
  | p :: ps => join p (conjoin ps)

private def each (count : Nat) (f : Fin count → Plan) : Plan := conjoin ((List.finRange count).map f)
private def onBoth (f : Bool → Plan) : Plan := join (f false) (f true)

private def classPlan (P : Program states symbols) (level : Fin 4) (side : Bool) : Plan :=
  let parent := row level side
  let forward := forwards level
  let child := row (nextLevel level)
  join (walk (!forward) parent) (join (links forward parent (child false) (child true))
    (join (uniqueHead parent) (onBoth fun branch =>
      join (each symbols fun a => copy forward parent (child branch) (symbol states a))
        (each states fun q => each symbols fun a => localStep P forward parent (child branch) branch q a))))

def computationPlan (P : Program states symbols) : Plan :=
  join root (join (each states (reject P)) (each 4 fun level => onBoth (classPlan P level)))

private theorem code_root (width states symbols : Nat) :
    planCode width root = encodeSyntax
      (requireClass (initialTag width states symbols) (rowTag width states symbols 0 false)) := by
  simp [root, requireClass, neg, code_unary, code_join, code_atom, atomCode, Operator.source,
    encodeSyntax, row_number, row, List.append_assoc]
  rfl

private theorem code_reject (P : Program states symbols) (width : Nat) (q : Fin states) :
    planCode width (reject P q) = encodeSyntax (avoidReject P width q) := by
  by_cases bad : P.kind q = .reject
  · simp [reject, avoidReject, bad, neg, code_unary, code_atom, atomCode, Operator.source, encodeSyntax,
      state_number, List.append_assoc]
  · simpa only [reject, avoidReject, bad, ite_false] using code_truth width

private theorem code_walk (width states symbols : Nat) (level : Fin 4) (side : Bool) :
    planCode width (walk (!forwards level) (row level side)) =
      encodeSyntax (walkRule width states symbols level side) := by
  generalize he : (!forwards level) = forward
  unfold walkRule
  rw [he]
  cases forward <;> simp [walk, Addresses.rowWalk, Addresses.onInitial, neg, code_unary, code_join, code_atom,
    code_endpoint width states symbols, code_successor width states symbols, atomCode, Operator.source,
    encodeSyntax, row_number, List.append_assoc]

private theorem code_links (width states symbols : Nat) (level : Fin 4) (side : Bool) :
    planCode width (links (forwards level) (row level side) (row (nextLevel level) false) (row (nextLevel level) true)) =
      encodeSyntax (linkRule width states symbols level side) := by
  simp [links, linkRule, Addresses.childLinks, Addresses.onInitial, neg, code_unary, code_join, code_atom,
    code_endpoint width states symbols, atomCode, Operator.source, encodeSyntax, row_number, List.append_assoc]

private theorem code_unique (width states symbols : Nat) (level : Fin 4) (side : Bool) :
    planCode width (uniqueHead (row level side)) =
      encodeSyntax (noSecondHead (rowTag width states symbols level side) (headTag width states symbols)) := by
  have headNumber : (headTag width states symbols).val = width + 9 := rfl
  simp [uniqueHead, noSecondHead, neg, code_unary, code_join, code_atom, atomCode, Operator.source, encodeSyntax,
    row_number, headNumber, List.append_assoc]

private theorem code_copy (width states symbols : Nat) (level : Fin 4) (side branch : Bool) (a : Fin symbols) :
    planCode width (copy (forwards level) (row level side) (row (nextLevel level) branch) (symbol states a)) =
      encodeSyntax (copyRule width states symbols (forwards level) (rowTag width states symbols level side)
        (rowTag width states symbols (nextLevel level) branch) a) := by
  have headNumber : (headTag width states symbols).val = width + 9 := rfl
  simp [copy, copyRule, Addresses.copyUnscanned, Addresses.agree, Addresses.either, neg, either, code_unary,
    code_join, code_atom, code_equality width states symbols, atomCode, Operator.source, encodeSyntax,
    row_number, symbol_number, headNumber, List.append_assoc]

private theorem code_action (width : Nat) (level : Fin 4) (side : Bool) (v : Var) (a : Action states symbols) :
    planCode width (action (row level side) v a) =
      encodeSyntax (Addresses.applyTransition (rowTag width states symbols level side)
        (headTag width states symbols) v (addressTags width states symbols) (a.label width)) := by
  have headNumber : (headTag width states symbols).val = width + 9 := rfl
  have zero : Addresses.endAddress false (addressTags width states symbols) = 0 := rfl
  have last : Addresses.endAddress true (addressTags width states symbols) =
      2 ^ (addressTags width states symbols).length - 1 := rfl
  obtain ⟨written, next, dir⟩ := a
  cases dir <;>
    simp [action, Addresses.applyTransition, Action.label, canMove, Addresses.canMove, moveHead, Addresses.moveHead,
      Addresses.headState, code_join, code_atom, atomCode, Operator.source, encodeSyntax, state_number,
      symbol_number, row_number, headNumber, neg, code_unary, Addresses.truth,
      code_successor width states symbols, code_endpoint width states symbols, zero, last, List.append_assoc]
  rfl

private theorem code_choices (width : Nat) (level : Fin 4) (side : Bool) (v : Var)
    (actions : List (Action states symbols)) :
    planCode width (choices (row level side) v actions) =
      encodeSyntax (Addresses.transitionChoices (rowTag width states symbols level side)
        (headTag width states symbols) v (addressTags width states symbols) (actions.map (Action.label · width))) := by
  induction actions with
  | nil => simp [planCode, choices, Instruction.code, Operator.source, Addresses.transitionChoices, encodeSyntax]
  | cons a more ih =>
    simp [choices, either, neg, code_unary, code_join, code_action (states := states) (symbols := symbols), ih,
      Addresses.transitionChoices, Addresses.either, Operator.source, encodeSyntax, List.append_assoc]

private theorem code_localStep (P : Program states symbols) (width : Nat) (level : Fin 4) (side branch : Bool)
    (q : Fin states) (a : Fin symbols) :
    planCode width (localStep P (forwards level) (row level side) (row (nextLevel level) branch) branch q a) =
      encodeSyntax (actionRule P width (forwards level) (rowTag width states symbols level side)
        (rowTag width states symbols (nextLevel level) branch) branch q a) := by
  have headNumber : (headTag width states symbols).val = width + 9 := rfl
  cases h : chosenActions P q a branch with
  | none => simpa only [localStep, actionRule, h] using code_truth width
  | some actions =>
    simp [localStep, actionRule, h, localRule, transition, Addresses.transitionRule, neg, code_unary, code_join,
      code_atom, code_equality width states symbols, code_choices, atomCode, Operator.source, encodeSyntax,
      row_number, symbol_number, state_number, headNumber, List.append_assoc]

private theorem code_each (width count : Nat) (f : Fin count → Plan) (g : Fin count → Guarded n)
    (eq : ∀ i, planCode width (f i) = encodeSyntax (g i)) :
    planCode width (each count f) = encodeSyntax (eachFin count g) := by
  unfold each eachFin
  induction List.finRange count with
  | nil => exact code_truth width
  | cons i rest ih =>
    simp [conjoin, conjunction, code_join, eq, ih, Operator.source, encodeSyntax, List.append_assoc]

private theorem code_both (width : Nat) (f : Bool → Plan) (g : Bool → Guarded n)
    (eq : ∀ b, planCode width (f b) = encodeSyntax (g b)) :
    planCode width (onBoth f) = encodeSyntax (both g) := by
  simp [onBoth, both, code_join, eq, Operator.source, encodeSyntax, List.append_assoc]

private theorem code_class (P : Program states symbols) (width : Nat) (level : Fin 4) (side : Bool) :
    planCode width (classPlan P level side) = encodeSyntax (classRules P width level side) := by
  have children : planCode width
      (onBoth fun branch =>
        join (each symbols fun a => copy (forwards level) (row level side) (row (nextLevel level) branch)
          (symbol states a))
          (each states fun q => each symbols fun a =>
            localStep P (forwards level) (row level side) (row (nextLevel level) branch) branch q a)) =
      encodeSyntax (both fun branch =>
        .and (eachFin symbols (copyRule width states symbols (forwards level) (rowTag width states symbols level side)
          (rowTag width states symbols (nextLevel level) branch)))
          (eachFin states fun q => eachFin symbols (actionRule P width (forwards level)
            (rowTag width states symbols level side) (rowTag width states symbols (nextLevel level) branch) branch q))) := by
    apply code_both
    intro branch
    have copied := code_each width symbols _ _ (code_copy width states symbols level side branch)
    have acted := code_each width states _ _ (fun q =>
      code_each width symbols _ _ (code_localStep P width level side branch q))
    simp [code_join, copied, acted, Operator.source, encodeSyntax, List.append_assoc]
  simp [classPlan, classRules, code_join, code_walk width states symbols, code_links width states symbols,
    code_unique width states symbols, children, Operator.source, encodeSyntax, List.append_assoc]

theorem computationPlan_code (P : Program states symbols) (width : Nat) :
    planCode width (computationPlan P) = encodeSyntax (computationRules P width) := by
  have rejects := code_each width states _ _ (code_reject P width)
  have classes := code_each width 4 _ _ (fun level => code_both width _ _ (code_class P width level))
  simp [computationPlan, computationRules, code_join, code_root width states symbols, rejects, classes,
    Operator.source, encodeSyntax, List.append_assoc]

end FO2PO.Decoding.GuardedWord.FormulaRuleSyntax

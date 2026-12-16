import FO2PO.Blocks
import FO2PO.Fibers
import FO2PO.Decision

import FO2PO.FiniteIndex

namespace FO2PO.BlockCompression

open FO2PO.NormalForm

/-- Marked endpoint slots for each original color: `false` = least block,
`true` = greatest block (when distinct from the least block). -/
abbrev Mark (k : Nat) := Fin k × Bool

/-- Refined colors after compressing ordinary blocks: either a marked endpoint
block (which keeps its actual points) or an ordinary representative carrying
its original color, its monotone direction-step index `0 .. 2k`, and whether
its internal template is a 2-point antichain (`true`) or a singleton (`false`). -/
inductive NewColor (k : Nat) where
  | marked (c : Fin k) (isLast : Bool)
  | ord (c : Fin k) (step : Fin (2 * k + 1)) (multi : Bool)
  deriving DecidableEq, Repr

def newColors (k : Nat) : Nat :=
  2 * k + 2 * (k * (2 * k + 1))

namespace NewColor

def orig {k : Nat} : NewColor k → Fin k
  | .marked c _ => c
  | .ord c _ _ => c

def isOrd {k : Nat} : NewColor k → Bool
  | .marked _ _ => false
  | .ord _ _ _ => true

def isMulti {k : Nat} : NewColor k → Bool
  | .ord _ _ true => true
  | _ => false

def toFin {k : Nat} : NewColor k → Fin (newColors k)
  | .marked c b =>
      ⟨2 * c.val + (if b then 1 else 0), by
        have hc := c.isLt
        unfold newColors
        cases b <;> simp <;> omega⟩
  | .ord c j b =>
      ⟨2 * k + ((c.val * (2 * k + 1) + j.val) * 2 + (if b then 1 else 0)), by
        have hc := c.isLt
        have hj := j.isLt
        have h1 : c.val * (2 * k + 1) + j.val + 1 ≤ k * (2 * k + 1) := by
          have : (c.val + 1) * (2 * k + 1) ≤ k * (2 * k + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
        unfold newColors
        cases b <;> simp <;> omega⟩

def ofFin {k : Nat} (x : Fin (newColors k)) : NewColor k :=
  if h : x.val < 2 * k then
    .marked ⟨x.val / 2, by omega⟩ (x.val % 2 == 1)
  else
    let d := x.val - 2 * k
    let p := d / 2
    let b := d % 2 == 1
    have hd : d < 2 * (k * (2 * k + 1)) := by
      have hx := x.isLt
      unfold newColors at hx
      omega
    have hp : p < k * (2 * k + 1) := by
      have : 2 * p ≤ d := Nat.mul_div_le d 2
      omega
    have hc : p / (2 * k + 1) < k := by
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
    .ord ⟨p / (2 * k + 1), hc⟩ ⟨p % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ b

theorem ofFin_toFin {k : Nat} (nc : NewColor k) : ofFin (toFin nc) = nc := by
  cases nc with
  | marked c b =>
    have hc := c.isLt
    unfold ofFin
    split
    · rename_i hlt
      cases b
      · congr 1
        · apply Fin.ext; simp [toFin]
        · simp [toFin]
      · congr 1
        · apply Fin.ext; simp [toFin]; omega
        · simp only [toFin, ite_true]
          have : (2 * c.val + 1) % 2 = 1 := by omega
          simp [this]
    · rename_i hge
      exfalso; apply hge
      cases b <;> simp [toFin] <;> omega
  | ord c j b =>
    have hc := c.isLt
    have hj := j.isLt
    unfold ofFin
    split
    · rename_i hlt
      exfalso
      simp only [toFin] at hlt
      omega
    · rename_i hge
      have hsub : (toFin (.ord c j b)).val - 2 * k =
          (c.val * (2 * k + 1) + j.val) * 2 + (if b then 1 else 0) := by
        simp only [toFin]; omega
      have hdiv2 : ((c.val * (2 * k + 1) + j.val) * 2 + (if b then 1 else 0)) / 2 =
          c.val * (2 * k + 1) + j.val := by cases b <;> simp <;> omega
      have hmod2 : (((c.val * (2 * k + 1) + j.val) * 2 + (if b then 1 else 0)) % 2 == 1) = b := by
        cases b <;> simp <;> omega
      have hdivk : (c.val * (2 * k + 1) + j.val) / (2 * k + 1) = c.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
      have hmodk : (c.val * (2 * k + 1) + j.val) % (2 * k + 1) = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      dsimp only
      congr 1
      · apply Fin.ext; dsimp; rw [hsub, hdiv2, hdivk]
      · apply Fin.ext; dsimp; rw [hsub, hdiv2, hmodk]
      · rw [hsub, hmod2]

theorem toFin_injective {k : Nat} {a b : NewColor k} (h : toFin a = toFin b) : a = b := by
  have := congrArg ofFin h
  simpa only [ofFin_toFin] using this

theorem toFin_ofFin {k : Nat} (x : Fin (newColors k)) : toFin (ofFin x) = x := by
  unfold ofFin
  split
  · rename_i h
    ext
    simp only [toFin]
    have hmod : x.val % 2 = 0 ∨ x.val % 2 = 1 := by omega
    rcases hmod with hm | hm <;> simp [hm] <;> omega
  · rename_i h
    ext
    simp only [toFin]
    have hdiv : ((x.val - 2 * k) / 2) / (2 * k + 1) * (2 * k + 1) +
        ((x.val - 2 * k) / 2) % (2 * k + 1) = (x.val - 2 * k) / 2 := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod _ _
    rw [hdiv]
    have hmod : (x.val - 2 * k) % 2 = 0 ∨ (x.val - 2 * k) % 2 = 1 := by omega
    rcases hmod with hm | hm <;> simp [hm] <;> omega

end NewColor

/-- Branch parameters for block compression. -/
structure BranchSpec (k : Nat) where
  markDir : Mark k → Mark k → Bool
  cutPos : Fin k → Mark k → Fin (2 * k + 2)

/-- Whether two distinct original colors are entangled by B5b. -/
def entangled (I : NormalForm.Input) (c₁ c₂ : Fin I.colors) : Bool :=
  decide (c₁ ≠ c₂ ∧ (.b5b c₁ c₂ ∈ I.clauses ∨ .b5b c₂ c₁ ∈ I.clauses))

def forbidSelf (I : NormalForm.Input) (c : Fin I.colors) : Bool :=
  decide (.b2b c c ∈ I.clauses ∨ .b3 c c ∈ I.clauses ∨ .b5b c c ∈ I.clauses)

def noOrd (I : NormalForm.Input) (c : Fin I.colors) : Bool :=
  forbidSelf I c || decide (.b1 c ∈ I.clauses ∨ .b2a c ∈ I.clauses ∨ .b4 c c ∈ I.clauses)

def noMultiOrd (I : NormalForm.Input) (c : Fin I.colors) : Bool :=
  noOrd I c || decide (.b5a c ∈ I.clauses)

def allOfOrig (k : Nat) (c : Fin k) : List (Fin (newColors k)) :=
  (List.finRange (newColors k)).filter (fun x => (NewColor.ofFin x).orig == c)

def allOrdOfOrig (k : Nat) (c : Fin k) : List (Fin (newColors k)) :=
  (List.finRange (newColors k)).filter (fun x =>
    (NewColor.ofFin x).orig == c && (NewColor.ofFin x).isOrd)

def allOfTargets (k : Nat) (ts : List (Fin k)) : List (Fin (newColors k)) :=
  (List.finRange (newColors k)).filter (fun x => (NewColor.ofFin x).orig ∈ ts)

theorem mem_allOfOrig {k : Nat} {c : Fin k} {x : Fin (newColors k)} :
    x ∈ allOfOrig k c ↔ (NewColor.ofFin x).orig = c := by
  simp [allOfOrig]

theorem mem_allOrdOfOrig {k : Nat} {c : Fin k} {x : Fin (newColors k)} :
    x ∈ allOrdOfOrig k c ↔ (NewColor.ofFin x).orig = c ∧ (NewColor.ofFin x).isOrd = true := by
  simp [allOrdOfOrig]

theorem mem_allOfTargets {k : Nat} {ts : List (Fin k)} {x : Fin (newColors k)} :
    x ∈ allOfTargets k ts ↔ (NewColor.ofFin x).orig ∈ ts := by
  simp [allOfTargets]

/-- Canonical direction between two marked slots of distinct colors. -/
def orientedMarkDir {k : Nat} (spec : BranchSpec k) (m₁ m₂ : Mark k) : Bool :=
  if m₁.1.val < m₂.1.val then spec.markDir m₁ m₂ else !spec.markDir m₂ m₁

def perColorClauses (I : NormalForm.Input) (c : Fin I.colors) :
    List (Clause (newColors I.colors)) :=
  let k := I.colors
  let f := NewColor.toFin (.marked c false)
  let l := NewColor.toFin (.marked c true)
  let ordList := (List.finRange (2 * k + 1)).flatMap fun j =>
    let s := NewColor.toFin (.ord c j false)
    let m := NewColor.toFin (.ord c j true)
    [Clause.b3 f s, Clause.b3 f m, Clause.b3 s l, Clause.b3 m l, Clause.b5b s m]
  let stepOrders := (List.finRange (2 * k + 1)).flatMap fun j₁ =>
    (List.finRange (2 * k + 1)).flatMap fun j₂ =>
      if j₁.val < j₂.val then
        [Clause.b3 (NewColor.toFin (.ord c j₁ false)) (NewColor.toFin (.ord c j₂ false)),
         Clause.b3 (NewColor.toFin (.ord c j₁ false)) (NewColor.toFin (.ord c j₂ true)),
         Clause.b3 (NewColor.toFin (.ord c j₁ true)) (NewColor.toFin (.ord c j₂ false)),
         Clause.b3 (NewColor.toFin (.ord c j₁ true)) (NewColor.toFin (.ord c j₂ true))]
      else []
  let forbidOrd :=
    if noOrd I c then
      Clause.b3 l l :: (allOrdOfOrig k c).map (fun x => Clause.b3 x x)
    else []
  let forbidMulti :=
    if noMultiOrd I c then
      (List.finRange (2 * k + 1)).map fun j =>
        Clause.b3 (NewColor.toFin (.ord c j true)) (NewColor.toFin (.ord c j true))
    else []
  Clause.b3 f l :: (ordList ++ stepOrders ++ forbidOrd ++ forbidMulti)

def structuralClauses (I : NormalForm.Input) : List (Clause (newColors I.colors)) :=
  let ordChains : List (Clause (newColors I.colors)) :=
    (List.finRange (newColors I.colors)).filterMap fun x =>
      if (NewColor.ofFin x).isOrd then some (.b5a x) else none
  ordChains ++ (List.finRange I.colors).flatMap (perColorClauses I)

def translateClause (I : NormalForm.Input) (spec : BranchSpec I.colors) :
    Clause I.colors → List (Clause (newColors I.colors))
  | .b1 c => [.b1 (NewColor.toFin (.marked c false))]
  | .b2a c => [.b2a (NewColor.toFin (.marked c false))]
  | .b2b c₁ c₂ =>
      if c₁ = c₂ then (allOfOrig I.colors c₁).map (fun x => .b3 x x)
      else (allOfOrig I.colors c₁).flatMap fun x =>
        (allOfOrig I.colors c₂).map fun y => .b2b x y
  | .b3 c₁ c₂ =>
      (allOfOrig I.colors c₁).flatMap fun x =>
        (allOfOrig I.colors c₂).map fun y => .b3 x y
  | .b4 c₁ c₂ =>
      if c₁ = c₂ then [.b4 (NewColor.toFin (.marked c₁ false)) (NewColor.toFin (.marked c₁ false))]
      else (allOfOrig I.colors c₁).flatMap fun x =>
        (allOfOrig I.colors c₂).map fun y => .b4 x y
  | .b5a c =>
      [.b5a (NewColor.toFin (.marked c false)), .b5a (NewColor.toFin (.marked c true))]
  | .b5b c₁ c₂ =>
      if c₁ = c₂ then (allOfOrig I.colors c₁).map (fun x => .b3 x x)
      else
        let marks (c : Fin I.colors) : List (Mark I.colors) := [(c, false), (c, true)]
        let mm := (marks c₁).flatMap fun m₁ =>
          (marks c₂).map fun m₂ =>
            let x := NewColor.toFin (.marked m₁.1 m₁.2)
            let y := NewColor.toFin (.marked m₂.1 m₂.2)
            if orientedMarkDir spec m₁ m₂ then .b3 x y else .b3 y x
        let om := (List.finRange (2 * I.colors + 1)).flatMap fun j =>
          (marks c₂).flatMap fun m₂ =>
            let y := NewColor.toFin (.marked m₂.1 m₂.2)
            let s := NewColor.toFin (.ord c₁ j false)
            let m := NewColor.toFin (.ord c₁ j true)
            if (spec.cutPos c₁ m₂).val ≤ j.val then [.b3 y s, .b3 y m]
            else [.b3 s y, .b3 m y]
        let mo := (marks c₁).flatMap fun m₁ =>
          (List.finRange (2 * I.colors + 1)).flatMap fun j =>
            let x := NewColor.toFin (.marked m₁.1 m₁.2)
            let s := NewColor.toFin (.ord c₂ j false)
            let m := NewColor.toFin (.ord c₂ j true)
            if (spec.cutPos c₂ m₁).val ≤ j.val then [.b3 x s, .b3 x m]
            else [.b3 s x, .b3 m x]
        let oo := (allOrdOfOrig I.colors c₁).flatMap fun x =>
          (allOrdOfOrig I.colors c₂).map fun y => .b5b x y
        mm ++ om ++ mo ++ oo
  | .b6 c ts =>
      (allOfOrig I.colors c).map fun x => .b6 x (allOfTargets I.colors ts)
  | .b7 c ts =>
      (allOfOrig I.colors c).map fun x => .b7 x (allOfTargets I.colors ts)
  | .b8 c ts =>
      (allOfOrig I.colors c).filterMap fun x =>
        if (NewColor.ofFin x).isMulti && decide (c ∈ ts) then none
        else some (.b8 x (allOfTargets I.colors ts))
  | .b9 allowed => [.b9 (allOfTargets I.colors allowed)]
  | .b10 ts => [.b10 (allOfTargets I.colors ts)]

def buildInput (I : NormalForm.Input) (spec : BranchSpec I.colors) : NormalForm.Input where
  colors := newColors I.colors
  clauses := structuralClauses I ++ I.clauses.flatMap (translateClause I spec)

theorem ord_has_b5a (I : NormalForm.Input) (spec : BranchSpec I.colors)
    (x : Fin (newColors I.colors)) (h : (NewColor.ofFin x).isOrd = true) :
    Clause.b5a x ∈ (buildInput I spec).clauses := by
  apply List.mem_append_left
  apply List.mem_append_left
  simp only [List.mem_filterMap, List.mem_finRange, true_and]
  exact ⟨x, by simp [h]⟩

/-- Every branch emitted by `buildInput` satisfies `ProtectedEntanglement`. -/
theorem buildInput_protected (I : NormalForm.Input) (spec : BranchSpec I.colors) :
    ProtectedEntanglement (buildInput I spec) := by
  intro t s hmem
  dsimp only [buildInput] at hmem
  rcases List.mem_append.mp hmem with hstruct | htrans
  · dsimp only [structuralClauses] at hstruct
    rcases List.mem_append.mp hstruct with hord | hper
    · simp only [List.mem_filterMap] at hord
      rcases hord with ⟨x, _, hx⟩
      split at hx <;> simp at hx
    · simp only [List.mem_flatMap, List.mem_finRange, true_and] at hper
      rcases hper with ⟨c, hc⟩
      dsimp only [perColorClauses] at hc
      simp only [List.mem_cons, List.mem_append, reduceCtorEq, false_or] at hc
      rcases hc with ((h1 | h2) | h3) | h4
      · simp only [List.mem_flatMap, List.mem_finRange, true_and] at h1
        rcases h1 with ⟨j, hj⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or] at hj
        cases hj
        refine ⟨(fun heq => by have h := NewColor.toFin_injective heq; cases h), ?_, ?_⟩
        · exact Or.inl (ord_has_b5a I spec _ (by simp [NewColor.ofFin_toFin, NewColor.isOrd]))
        · exact Or.inl (ord_has_b5a I spec _ (by simp [NewColor.ofFin_toFin, NewColor.isOrd]))
      · simp only [List.mem_flatMap, List.mem_finRange, true_and] at h2
        rcases h2 with ⟨j₁, j₂, hj⟩
        split at hj <;> simp at hj
      · split at h3
        · simp at h3
        · simp at h3
      · split at h4
        · simp at h4
        · simp at h4
  · simp only [List.mem_flatMap] at htrans
    rcases htrans with ⟨cl, _, hcl⟩
    cases cl with
    | b1 _ | b2a _ | b5a _ | b9 _ | b10 _ => simp [translateClause] at hcl
    | b2b c₁ c₂ =>
      simp only [translateClause] at hcl
      split at hcl <;> simp at hcl
    | b3 c₁ c₂ => simp [translateClause] at hcl
    | b4 c₁ c₂ =>
      simp only [translateClause] at hcl
      split at hcl <;> simp at hcl
    | b6 _ _ | b7 _ _ => simp [translateClause] at hcl
    | b8 _ _ =>
      simp only [translateClause, List.mem_filterMap] at hcl
      rcases hcl with ⟨x, _, hx⟩
      split at hx <;> simp at hx
    | b5b c₁ c₂ =>
      simp only [translateClause] at hcl
      split at hcl
      · simp at hcl
      · rename_i hne
        simp only [List.mem_append] at hcl
        rcases hcl with ((hmm | hom) | hmo) | hoo
        · simp only [List.mem_flatMap, List.mem_map] at hmm
          rcases hmm with ⟨m₁, _, m₂, _, h⟩
          split at h <;> simp at h
        · simp only [List.mem_flatMap] at hom
          rcases hom with ⟨j, _, m₂, _, h⟩
          split at h <;> simp at h
        · simp only [List.mem_flatMap] at hmo
          rcases hmo with ⟨m₁, _, j, _, h⟩
          split at h <;> simp at h
        · simp only [List.mem_flatMap, List.mem_map] at hoo
          rcases hoo with ⟨x, hx, y, hy, heq⟩
          cases heq
          have hx' := mem_allOrdOfOrig.mp hx
          have hy' := mem_allOrdOfOrig.mp hy
          refine ⟨fun hxy => hne (hx'.1.symm.trans (by rw [hxy]; exact hy'.1)),
            Or.inl (ord_has_b5a I spec t hx'.2), Or.inl (ord_has_b5a I spec s hy'.2)⟩

def buildProtected (I : NormalForm.Input) (spec : BranchSpec I.colors) :
    Decision.ProtectedInput :=
  ⟨buildInput I spec, buildInput_protected I spec⟩

/-! ### Soundness: fiber substitution restores a model of the original input -/

section Soundness

variable {I : NormalForm.Input} {spec : BranchSpec I.colors}

def templateFibers (N : ColoredOrder (newColors I.colors)) : Fibers N where
  Point a := if (NewColor.ofFin (N.color a)).isMulti then Bool else Unit
  nonempty a := by
    by_cases h : (NewColor.ofFin (N.color a)).isMulti
    · simp only [h, ite_true]; exact ⟨false⟩
    · simp only [h]; exact ⟨()⟩
  lt _ _ _ := False
  irrefl _ _ h := h
  trans _ _ _ _ h _ := h.elim

/-- Reconstruct a model of `I` by replacing each multi-template representative
with a 2-point antichain and every other point with a singleton fiber. -/
def expandModel (N : ColoredOrder (newColors I.colors)) : ColoredOrder I.colors where
  Domain := (templateFibers (I := I) N).sum.Domain
  nonempty := (templateFibers (I := I) N).sum.nonempty
  color p := (NewColor.ofFin (N.color p.1)).orig
  lt := (templateFibers (I := I) N).sum.lt
  irrefl := (templateFibers (I := I) N).sum.irrefl
  trans := (templateFibers (I := I) N).sum.trans

private theorem expandModel_lt_iff {N : ColoredOrder (newColors I.colors)}
    {p q : (expandModel (I := I) N).Domain} :
    (expandModel (I := I) N).lt p q ↔ N.lt p.1 q.1 := by
  constructor
  · rintro (h | ⟨_, h'⟩)
    · exact h
    · exact False.elim h'
  · exact Or.inl

private theorem b3_self_empty {N : ColoredOrder (newColors I.colors)}
    (hN : Models (buildInput I spec) N) {x : Fin (newColors I.colors)}
    (hmem : Clause.b3 x x ∈ (buildInput I spec).clauses) (a : N.Domain) (ha : N.color a = x) :
    False :=
  N.irrefl a (hN _ hmem a a ha ha)

private theorem mem_trans_clauses {cl : Clause I.colors} (hcl : cl ∈ I.clauses)
    {c' : Clause (newColors I.colors)} (hc' : c' ∈ translateClause I spec cl) :
    c' ∈ (buildInput I spec).clauses := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨cl, hcl, hc'⟩

private theorem mem_perColor {c : Fin I.colors} {cl : Clause (newColors I.colors)}
    (h : cl ∈ perColorClauses I c) :
    cl ∈ (buildInput I spec).clauses := by
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨c, List.mem_finRange c, h⟩

private theorem only_first_of_noOrd {N : ColoredOrder (newColors I.colors)}
    (hN : Models (buildInput I spec) N) {c : Fin I.colors} (hno : noOrd I c = true)
    (a : N.Domain) (ha : (NewColor.ofFin (N.color a)).orig = c) :
    N.color a = NewColor.toFin (.marked c false) := by
  cases hnc : NewColor.ofFin (N.color a) with
  | marked c' b =>
    have hc' : c' = c := by simpa [hnc, NewColor.orig] using ha
    subst c'
    cases b
    · rw [← hnc, NewColor.toFin_ofFin]
    · exfalso
      have hcol : N.color a = NewColor.toFin (.marked c true) := by
        rw [← hnc, NewColor.toFin_ofFin]
      have hmem : Clause.b3 (NewColor.toFin (.marked c true)) (NewColor.toFin (.marked c true)) ∈
          (buildInput I spec).clauses := by
        apply mem_perColor (c := c)
        simp [perColorClauses, hno]
      exact b3_self_empty hN hmem a hcol
  | ord c' j b =>
    exfalso
    have hc' : c' = c := by simpa [hnc, NewColor.orig] using ha
    subst c'
    have hmem : Clause.b3 (N.color a) (N.color a) ∈ (buildInput I spec).clauses := by
      apply mem_perColor (c := c)
      simp only [perColorClauses, hno, ite_true, List.mem_cons, List.mem_append, List.mem_map]
      right; left; right; right
      exact ⟨N.color a, mem_allOrdOfOrig.mpr ⟨ha, by simp [hnc, NewColor.isOrd]⟩, rfl⟩
    exact b3_self_empty hN hmem a rfl

private theorem not_multi_of_noMultiOrd {N : ColoredOrder (newColors I.colors)}
    (hN : Models (buildInput I spec) N) {c : Fin I.colors} (hno : noMultiOrd I c = true)
    (a : N.Domain) (ha : (NewColor.ofFin (N.color a)).orig = c) :
    (NewColor.ofFin (N.color a)).isMulti = false := by
  cases hnc : NewColor.ofFin (N.color a) with
  | marked _ _ => rfl
  | ord c' j b =>
    cases b
    · rfl
    · exfalso
      have hc' : c' = c := by simpa [hnc, NewColor.orig] using ha
      subst c'
      have hcol : N.color a = NewColor.toFin (.ord c j true) := by
        rw [← hnc, NewColor.toFin_ofFin]
      have hmem : Clause.b3 (NewColor.toFin (.ord c j true)) (NewColor.toFin (.ord c j true)) ∈
          (buildInput I spec).clauses := by
        apply mem_perColor (c := c)
        simp only [perColorClauses, hno, ite_true, List.mem_cons, List.mem_append, List.mem_map]
        right; right
        exact ⟨j, List.mem_finRange j, rfl⟩
      exact b3_self_empty hN hmem a hcol

private theorem same_orig_comparable_of_b5a {N : ColoredOrder (newColors I.colors)}
    (hN : Models (buildInput I spec) N) {c : Fin I.colors} (hb5a : Clause.b5a c ∈ I.clauses)
    {a b : N.Domain} (ha : (NewColor.ofFin (N.color a)).orig = c)
    (hb : (NewColor.ofFin (N.color b)).orig = c) (hne : a ≠ b) :
    N.lt a b ∨ N.lt b a := by
  have hnoM : noMultiOrd I c = true := by simp [noMultiOrd, hb5a]
  have hna := not_multi_of_noMultiOrd hN hnoM a ha
  have hnb := not_multi_of_noMultiOrd hN hnoM b hb
  have hmkB3 := fun cl (h : cl ∈ perColorClauses I c) => hN cl (mem_perColor (c := c) h)
  cases hca : NewColor.ofFin (N.color a) <;> cases hcb : NewColor.ofFin (N.color b)
  · rename_i ca ba cb bb
    have hca_eq : ca = c := by simpa [hca, NewColor.orig] using ha
    subst ca
    have hcb_eq : cb = c := by simpa [hcb, NewColor.orig] using hb
    subst cb
    have hfa : N.color a = NewColor.toFin (.marked c ba) := by rw [← hca, NewColor.toFin_ofFin]
    have hfb : N.color b = NewColor.toFin (.marked c bb) := by rw [← hcb, NewColor.toFin_ofFin]
    cases ba <;> cases bb
    · exact hN (.b5a (NewColor.toFin (.marked c false)))
        (mem_trans_clauses hb5a (by dsimp [translateClause]; exact List.mem_cons_self ..)) a b hfa hfb hne
    · exact Or.inl (hmkB3 (.b3 (NewColor.toFin (.marked c false)) (NewColor.toFin (.marked c true)))
        (by simp [perColorClauses]) a b hfa hfb)
    · exact Or.inr (hmkB3 (.b3 (NewColor.toFin (.marked c false)) (NewColor.toFin (.marked c true)))
        (by simp [perColorClauses]) b a hfb hfa)
    · exact hN (.b5a (NewColor.toFin (.marked c true)))
        (mem_trans_clauses hb5a (by dsimp [translateClause]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))) a b hfa hfb hne
  · rename_i ca ba cb jb mb
    have hca_eq : ca = c := by simpa [hca, NewColor.orig] using ha
    subst ca
    have hcb_eq : cb = c := by simpa [hcb, NewColor.orig] using hb
    subst cb
    have hmb : mb = false := by cases mb <;> simp [hcb, NewColor.isMulti] at hnb ⊢
    subst hmb
    have hfa : N.color a = NewColor.toFin (.marked c ba) := by rw [← hca, NewColor.toFin_ofFin]
    have hfb : N.color b = NewColor.toFin (.ord c jb false) := by rw [← hcb, NewColor.toFin_ofFin]
    cases ba
    · exact Or.inl (hmkB3 (.b3 (NewColor.toFin (.marked c false)) (NewColor.toFin (.ord c jb false))) (by
        simp only [perColorClauses, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        right; left; left; left; exact ⟨jb, by simp⟩) a b hfa hfb)
    · exact Or.inr (hmkB3 (.b3 (NewColor.toFin (.ord c jb false)) (NewColor.toFin (.marked c true))) (by
        simp only [perColorClauses, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        right; left; left; left; exact ⟨jb, by simp⟩) b a hfb hfa)
  · rename_i ca ja ma cb bb
    have hca_eq : ca = c := by simpa [hca, NewColor.orig] using ha
    subst ca
    have hcb_eq : cb = c := by simpa [hcb, NewColor.orig] using hb
    subst cb
    have hma : ma = false := by cases ma <;> simp [hca, NewColor.isMulti] at hna ⊢
    subst hma
    have hfa : N.color a = NewColor.toFin (.ord c ja false) := by rw [← hca, NewColor.toFin_ofFin]
    have hfb : N.color b = NewColor.toFin (.marked c bb) := by rw [← hcb, NewColor.toFin_ofFin]
    cases bb
    · exact Or.inr (hmkB3 (.b3 (NewColor.toFin (.marked c false)) (NewColor.toFin (.ord c ja false))) (by
        simp only [perColorClauses, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        right; left; left; left; exact ⟨ja, by simp⟩) b a hfb hfa)
    · exact Or.inl (hmkB3 (.b3 (NewColor.toFin (.ord c ja false)) (NewColor.toFin (.marked c true))) (by
        simp only [perColorClauses, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        right; left; left; left; exact ⟨ja, by simp⟩) a b hfa hfb)
  · rename_i ca ja ma cb jb mb
    have hca_eq : ca = c := by simpa [hca, NewColor.orig] using ha
    subst ca
    have hcb_eq : cb = c := by simpa [hcb, NewColor.orig] using hb
    subst cb
    have hma : ma = false := by cases ma <;> simp [hca, NewColor.isMulti] at hna ⊢
    subst hma
    have hmb : mb = false := by cases mb <;> simp [hcb, NewColor.isMulti] at hnb ⊢
    subst hmb
    have hfa : N.color a = NewColor.toFin (.ord c ja false) := by rw [← hca, NewColor.toFin_ofFin]
    have hfb : N.color b = NewColor.toFin (.ord c jb false) := by rw [← hcb, NewColor.toFin_ofFin]
    by_cases hjeq : ja = jb
    · subst hjeq
      exact hN (.b5a (N.color a)) (ord_has_b5a I spec _ (by simp [hca, NewColor.isOrd])) a b rfl (hfb.trans hfa.symm) hne
    · by_cases hlt : ja.val < jb.val
      · exact Or.inl (hmkB3 (.b3 (NewColor.toFin (.ord c ja false)) (NewColor.toFin (.ord c jb false))) (by
          simp only [perColorClauses, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
          right; left; left; right; exact ⟨ja, jb, by simp [hlt]⟩) a b hfa hfb)
      · have hgt : jb.val < ja.val := by
          have : ja.val ≠ jb.val := fun h => hjeq (Fin.ext h)
          omega
        exact Or.inr (hmkB3 (.b3 (NewColor.toFin (.ord c jb false)) (NewColor.toFin (.ord c ja false))) (by
          simp only [perColorClauses, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
          right; left; left; right; exact ⟨jb, ja, by simp [hgt]⟩) b a hfb hfa)

private theorem eq_of_eq_unit {α : Type} (h : α = Unit) (x y : α) : x = y := by
  subst h; cases x; cases y; rfl

theorem expandModel_models {N : ColoredOrder (newColors I.colors)}
    (hN : Models (buildInput I spec) N) : Models I (expandModel (I := I) N) := by
  intro cl hcl
  cases cl with
  | b1 c =>
    intro p q hp hq
    have hno : noOrd I c = true := by simp [noOrd, hcl]
    have hpa := only_first_of_noOrd hN hno p.1 hp
    have hqa := only_first_of_noOrd hN hno q.1 hq
    have heq : p.1 = q.1 := hN (.b1 (NewColor.toFin (.marked c false)))
      (mem_trans_clauses hcl (by dsimp [translateClause]; exact List.mem_cons_self ..)) p.1 q.1 hpa hqa
    rcases p with ⟨a, pa⟩
    rcases q with ⟨b, qb⟩
    dsimp at heq
    subst b
    have hnm : (NewColor.ofFin (N.color a)).isMulti = false := by
      simp [hpa, NewColor.ofFin_toFin, NewColor.isMulti]
    have hUnit : (templateFibers (I := I) N).Point a = Unit := by simp [templateFibers, hnm]
    rw [eq_of_eq_unit hUnit pa qb]
  | b2a c =>
    intro p q hp hq hne
    have hno : noOrd I c = true := by simp [noOrd, hcl]
    have hpa := only_first_of_noOrd hN hno p.1 hp
    have hqa := only_first_of_noOrd hN hno q.1 hq
    refine ⟨hne, ?_, ?_⟩
    · intro hlt
      have hlt' := expandModel_lt_iff.mp hlt
      have hne1 : p.1 ≠ q.1 := fun h => N.irrefl _ (h ▸ hlt')
      exact (hN (.b2a (NewColor.toFin (.marked c false)))
        (mem_trans_clauses hcl (by dsimp [translateClause]; exact List.mem_cons_self ..)) p.1 q.1 hpa hqa hne1).2.1 hlt'
    · intro hlt
      have hlt' := expandModel_lt_iff.mp hlt
      have hne1 : q.1 ≠ p.1 := fun h => N.irrefl _ (h ▸ hlt')
      exact (hN (.b2a (NewColor.toFin (.marked c false)))
        (mem_trans_clauses hcl (by dsimp [translateClause]; exact List.mem_cons_self ..)) q.1 p.1 hqa hpa hne1).2.1 hlt'
  | b2b c₁ c₂ =>
    intro p q hp hq
    by_cases heq : c₁ = c₂
    · subst heq
      exfalso
      have hmem : Clause.b3 (N.color p.1) (N.color p.1) ∈ (buildInput I spec).clauses :=
        mem_trans_clauses hcl (by
          simp only [translateClause, ite_true, List.mem_map]
          exact ⟨N.color p.1, mem_allOfOrig.mpr hp, rfl⟩)
      exact b3_self_empty hN hmem p.1 rfl
    · have hmem : Clause.b2b (N.color p.1) (N.color q.1) ∈ (buildInput I spec).clauses :=
        mem_trans_clauses hcl (by
          simp only [translateClause, heq, ite_false, List.mem_flatMap, List.mem_map]
          exact ⟨N.color p.1, mem_allOfOrig.mpr hp, N.color q.1, mem_allOfOrig.mpr hq, rfl⟩)
      have hi := hN _ hmem p.1 q.1 rfl rfl
      exact ⟨fun h => hi.1 (congrArg Sigma.fst h),
        fun h => hi.2.1 (expandModel_lt_iff.mp h),
        fun h => hi.2.2 (expandModel_lt_iff.mp h)⟩
  | b3 c₁ c₂ =>
    intro p q hp hq
    have hmem : Clause.b3 (N.color p.1) (N.color q.1) ∈ (buildInput I spec).clauses :=
      mem_trans_clauses hcl (by
        simp only [translateClause, List.mem_flatMap, List.mem_map]
        exact ⟨N.color p.1, mem_allOfOrig.mpr hp, N.color q.1, mem_allOfOrig.mpr hq, rfl⟩)
    exact expandModel_lt_iff.mpr (hN _ hmem p.1 q.1 rfl rfl)
  | b4 c₁ c₂ =>
    intro p q hp hq hlt
    have hlt' := expandModel_lt_iff.mp hlt
    by_cases heq : c₁ = c₂
    · subst heq
      have hno : noOrd I c₁ = true := by simp [noOrd, hcl]
      have hpa := only_first_of_noOrd hN hno p.1 hp
      have hqa := only_first_of_noOrd hN hno q.1 hq
      exact hN (.b4 (NewColor.toFin (.marked c₁ false)) (NewColor.toFin (.marked c₁ false)))
        (mem_trans_clauses hcl (by dsimp [translateClause]; simp only [ite_true]; exact List.mem_cons_self ..)) p.1 q.1 hpa hqa hlt'
    · have hmem : Clause.b4 (N.color p.1) (N.color q.1) ∈ (buildInput I spec).clauses :=
        mem_trans_clauses hcl (by
          simp only [translateClause, heq, ite_false, List.mem_flatMap, List.mem_map]
          exact ⟨N.color p.1, mem_allOfOrig.mpr hp, N.color q.1, mem_allOfOrig.mpr hq, rfl⟩)
      exact hN _ hmem p.1 q.1 rfl rfl hlt'
  | b5a c =>
    intro p q hp hq hne
    have hnoM : noMultiOrd I c = true := by simp [noMultiOrd, hcl]
    have hne1 : p.1 ≠ q.1 := by
      intro h1
      apply hne
      rcases p with ⟨a, pa⟩
      rcases q with ⟨b, qb⟩
      dsimp at h1
      subst b
      have hnm := not_multi_of_noMultiOrd hN hnoM a hp
      have hUnit : (templateFibers (I := I) N).Point a = Unit := by simp [templateFibers, hnm]
      rw [eq_of_eq_unit hUnit pa qb]
    exact (same_orig_comparable_of_b5a hN hcl hp hq hne1).elim
      (fun h => Or.inl (expandModel_lt_iff.mpr h))
      (fun h => Or.inr (expandModel_lt_iff.mpr h))
  | b5b c₁ c₂ =>
    intro p q hp hq
    by_cases heq : c₁ = c₂
    · subst heq
      exfalso
      have hmem : Clause.b3 (N.color p.1) (N.color p.1) ∈ (buildInput I spec).clauses :=
        mem_trans_clauses hcl (by
          simp only [translateClause, ite_true, List.mem_map]
          exact ⟨N.color p.1, mem_allOfOrig.mpr hp, rfl⟩)
      exact b3_self_empty hN hmem p.1 rfl
    · cases hca : NewColor.ofFin (N.color p.1) <;> cases hcb : NewColor.ofFin (N.color q.1)
      · rename_i ca ba cb bb
        have hca_eq : ca = c₁ := by simpa [expandModel, hca, NewColor.orig] using hp
        subst ca
        have hcb_eq : cb = c₂ := by simpa [expandModel, hcb, NewColor.orig] using hq
        subst cb
        have hfa : N.color p.1 = NewColor.toFin (.marked c₁ ba) := by rw [← hca, NewColor.toFin_ofFin]
        have hfb : N.color q.1 = NewColor.toFin (.marked c₂ bb) := by rw [← hcb, NewColor.toFin_ofFin]
        have hmem : (if orientedMarkDir spec (c₁, ba) (c₂, bb) then
            Clause.b3 (NewColor.toFin (.marked c₁ ba)) (NewColor.toFin (.marked c₂ bb))
          else
            Clause.b3 (NewColor.toFin (.marked c₂ bb)) (NewColor.toFin (.marked c₁ ba))) ∈
            (buildInput I spec).clauses := by
          apply mem_trans_clauses hcl
          dsimp only [translateClause]
          simp only [heq, ite_false]
          simp only [List.mem_append, List.mem_flatMap, List.mem_map]
          left; left; left
          refine ⟨(c₁, ba), by cases ba <;> simp, (c₂, bb), by cases bb <;> simp, rfl⟩
        cases hd : orientedMarkDir spec (c₁, ba) (c₂, bb)
        · simp only [hd, Bool.false_eq_true, ite_false] at hmem
          exact Or.inr (expandModel_lt_iff.mpr (hN _ hmem q.1 p.1 hfb hfa))
        · simp only [hd, ite_true] at hmem
          exact Or.inl (expandModel_lt_iff.mpr (hN _ hmem p.1 q.1 hfa hfb))
      · rename_i ca ba cb jb mb
        have hca_eq : ca = c₁ := by simpa [expandModel, hca, NewColor.orig] using hp
        subst ca
        have hcb_eq : cb = c₂ := by simpa [expandModel, hcb, NewColor.orig] using hq
        subst cb
        have hfa : N.color p.1 = NewColor.toFin (.marked c₁ ba) := by rw [← hca, NewColor.toFin_ofFin]
        have hfb : N.color q.1 = NewColor.toFin (.ord c₂ jb mb) := by rw [← hcb, NewColor.toFin_ofFin]
        by_cases hcut : (spec.cutPos c₂ (c₁, ba)).val ≤ jb.val
        · have hmem : Clause.b3 (NewColor.toFin (.marked c₁ ba)) (NewColor.toFin (.ord c₂ jb mb)) ∈
              (buildInput I spec).clauses := by
            apply mem_trans_clauses hcl
            dsimp only [translateClause]
            simp only [heq, ite_false]
            simp only [List.mem_append, List.mem_flatMap]
            left; right
            refine ⟨(c₁, ba), by cases ba <;> simp, jb, List.mem_finRange jb, ?_⟩
            cases mb <;> simp [hcut]
          exact Or.inl (expandModel_lt_iff.mpr (hN _ hmem p.1 q.1 hfa hfb))
        · have hmem : Clause.b3 (NewColor.toFin (.ord c₂ jb mb)) (NewColor.toFin (.marked c₁ ba)) ∈
              (buildInput I spec).clauses := by
            apply mem_trans_clauses hcl
            dsimp only [translateClause]
            simp only [heq, ite_false]
            simp only [List.mem_append, List.mem_flatMap]
            left; right
            refine ⟨(c₁, ba), by cases ba <;> simp, jb, List.mem_finRange jb, ?_⟩
            cases mb <;> simp [hcut]
          exact Or.inr (expandModel_lt_iff.mpr (hN _ hmem q.1 p.1 hfb hfa))
      · rename_i ca ja ma cb bb
        have hca_eq : ca = c₁ := by simpa [expandModel, hca, NewColor.orig] using hp
        subst ca
        have hcb_eq : cb = c₂ := by simpa [expandModel, hcb, NewColor.orig] using hq
        subst cb
        have hfa : N.color p.1 = NewColor.toFin (.ord c₁ ja ma) := by rw [← hca, NewColor.toFin_ofFin]
        have hfb : N.color q.1 = NewColor.toFin (.marked c₂ bb) := by rw [← hcb, NewColor.toFin_ofFin]
        by_cases hcut : (spec.cutPos c₁ (c₂, bb)).val ≤ ja.val
        · have hmem : Clause.b3 (NewColor.toFin (.marked c₂ bb)) (NewColor.toFin (.ord c₁ ja ma)) ∈
              (buildInput I spec).clauses := by
            apply mem_trans_clauses hcl
            dsimp only [translateClause]
            simp only [heq, ite_false]
            simp only [List.mem_append, List.mem_flatMap]
            left; left; right
            refine ⟨ja, List.mem_finRange ja, (c₂, bb), by cases bb <;> simp, ?_⟩
            cases ma <;> simp [hcut]
          exact Or.inr (expandModel_lt_iff.mpr (hN _ hmem q.1 p.1 hfb hfa))
        · have hmem : Clause.b3 (NewColor.toFin (.ord c₁ ja ma)) (NewColor.toFin (.marked c₂ bb)) ∈
              (buildInput I spec).clauses := by
            apply mem_trans_clauses hcl
            dsimp only [translateClause]
            simp only [heq, ite_false]
            simp only [List.mem_append, List.mem_flatMap]
            left; left; right
            refine ⟨ja, List.mem_finRange ja, (c₂, bb), by cases bb <;> simp, ?_⟩
            cases ma <;> simp [hcut]
          exact Or.inl (expandModel_lt_iff.mpr (hN _ hmem p.1 q.1 hfa hfb))
      · rename_i ca ja ma cb jb mb
        have hmem : Clause.b5b (N.color p.1) (N.color q.1) ∈ (buildInput I spec).clauses := by
          apply mem_trans_clauses hcl
          dsimp only [translateClause]
          simp only [heq, ite_false]
          simp only [List.mem_append, List.mem_flatMap, List.mem_map]
          right
          exact ⟨N.color p.1, mem_allOrdOfOrig.mpr ⟨hp, by simp [hca, NewColor.isOrd]⟩,
            N.color q.1, mem_allOrdOfOrig.mpr ⟨hq, by simp [hcb, NewColor.isOrd]⟩, rfl⟩
        exact (hN _ hmem p.1 q.1 rfl rfl).elim
          (fun h => Or.inl (expandModel_lt_iff.mpr h))
          (fun h => Or.inr (expandModel_lt_iff.mpr h))
  | b6 c ts =>
    intro p hp
    have hmem : Clause.b6 (N.color p.1) (allOfTargets I.colors ts) ∈
        (buildInput I spec).clauses :=
      mem_trans_clauses hcl (by
        simp only [translateClause, List.mem_map]
        exact ⟨N.color p.1, mem_allOfOrig.mpr hp, rfl⟩)
    obtain ⟨b, hb, hlt⟩ := hN _ hmem p.1 rfl
    obtain ⟨pb⟩ := (templateFibers (I := I) N).nonempty b
    exact ⟨⟨b, pb⟩, mem_allOfTargets.mp hb, expandModel_lt_iff.mpr hlt⟩
  | b7 c ts =>
    intro p hp
    have hmem : Clause.b7 (N.color p.1) (allOfTargets I.colors ts) ∈
        (buildInput I spec).clauses :=
      mem_trans_clauses hcl (by
        simp only [translateClause, List.mem_map]
        exact ⟨N.color p.1, mem_allOfOrig.mpr hp, rfl⟩)
    obtain ⟨b, hb, hlt⟩ := hN _ hmem p.1 rfl
    obtain ⟨pb⟩ := (templateFibers (I := I) N).nonempty b
    exact ⟨⟨b, pb⟩, mem_allOfTargets.mp hb, expandModel_lt_iff.mpr hlt⟩
  | b8 c ts =>
    intro p hp
    by_cases hmult : (NewColor.ofFin (N.color p.1)).isMulti = true ∧ c ∈ ts
    · rcases p with ⟨a, pa⟩
      have hM : (NewColor.ofFin (N.color a)).isMulti = true := hmult.1
      have hBool : (templateFibers (I := I) N).Point a = Bool := by
        simp [templateFibers, hM]
      let b : Bool := cast hBool pa
      let pb' : (templateFibers (I := I) N).Point a := cast hBool.symm (!b)
      refine ⟨⟨a, pb'⟩, hp ▸ hmult.2, ?_, fun h => N.irrefl a (expandModel_lt_iff.mp h),
        fun h => N.irrefl a (expandModel_lt_iff.mp h)⟩
      intro heq
      have h2 : pa = pb' := by
        injection heq with _ h
      have h3 : b = !b := by
        calc
          b = cast hBool pa := rfl
          _ = cast hBool pb' := congrArg (cast hBool) h2
          _ = !b := by simp [pb']
      cases hb' : b <;> simp [hb'] at h3
    · have hmem : Clause.b8 (N.color p.1) (allOfTargets I.colors ts) ∈
          (buildInput I spec).clauses := by
        apply mem_trans_clauses hcl
        simp only [translateClause, List.mem_filterMap]
        refine ⟨N.color p.1, mem_allOfOrig.mpr hp, ?_⟩
        have hf : ((NewColor.ofFin (N.color p.1)).isMulti && decide (c ∈ ts)) = false := by
          cases hm : (NewColor.ofFin (N.color p.1)).isMulti
          · rfl
          · by_cases ht : c ∈ ts
            · exact False.elim (hmult ⟨hm, ht⟩)
            · simp [ht]
        simp [hf]
      obtain ⟨b, hb, hinc⟩ := hN _ hmem p.1 rfl
      obtain ⟨pb⟩ := (templateFibers (I := I) N).nonempty b
      exact ⟨⟨b, pb⟩, mem_allOfTargets.mp hb, Fibers.incomparable_lifts (templateFibers (I := I) N) hinc⟩
  | b9 allowed =>
    intro p
    have hmem : Clause.b9 (allOfTargets I.colors allowed) ∈ (buildInput I spec).clauses :=
      mem_trans_clauses hcl (by simp [translateClause])
    exact mem_allOfTargets.mp (hN _ hmem p.1)
  | b10 ts =>
    have hmem : Clause.b10 (allOfTargets I.colors ts) ∈ (buildInput I spec).clauses :=
      mem_trans_clauses hcl (by simp [translateClause])
    obtain ⟨a, ha⟩ := hN _ hmem
    obtain ⟨pa⟩ := (templateFibers (I := I) N).nonempty a
    exact ⟨⟨a, pa⟩, mem_allOfTargets.mp ha⟩

theorem soundness (I : NormalForm.Input) (spec : BranchSpec I.colors) :
    Decision.ProtectedSat (buildProtected I spec) → Decision.NormalSat I := by
  rintro ⟨N, hN⟩
  exact ⟨expandModel (I := I) N, expandModel_models hN⟩

end Soundness

/-! ### Completeness: marking endpoint blocks, pruning, and quotienting ordinary blocks -/

section Completeness

def IsFirst (M : ColoredOrder k) (x : M.Domain) : Prop :=
  ∀ y, M.color y = M.color x → ¬ M.Block x y → M.lt x y

def IsLast (M : ColoredOrder k) (x : M.Domain) : Prop :=
  ∀ y, M.color y = M.color x → ¬ M.Block x y → M.lt y x

private theorem isFirst_invariant {k : Nat} {M : ColoredOrder k} {x y : M.Domain}
    (hxy : M.Block x y) :
    IsFirst M x ↔ IsFirst M y := by
  constructor
  · intro hf z hcz hsep
    have hcx : M.color z = M.color x := hcz.trans hxy.color_eq.symm
    have hsepx : ¬ M.Block x z := fun h => hsep (hxy.symm.trans h)
    exact (hxy.uniform_same_color hcx.symm hsepx).1.mp (hf z hcx hsepx)
  · intro hf z hcz hsep
    have hcy : M.color z = M.color y := hcz.trans hxy.color_eq
    have hsepy : ¬ M.Block y z := fun h => hsep (hxy.trans h)
    exact (hxy.uniform_same_color hcz.symm hsep).1.mpr (hf z hcy hsepy)

private theorem isLast_invariant {k : Nat} {M : ColoredOrder k} {x y : M.Domain}
    (hxy : M.Block x y) :
    IsLast M x ↔ IsLast M y := by
  constructor
  · intro hl z hcz hsep
    have hcx : M.color z = M.color x := hcz.trans hxy.color_eq.symm
    have hsepx : ¬ M.Block x z := fun h => hsep (hxy.symm.trans h)
    exact (hxy.uniform_same_color hcx.symm hsepx).2.mp (hl z hcx hsepx)
  · intro hl z hcz hsep
    have hcy : M.color z = M.color y := hcz.trans hxy.color_eq
    have hsepy : ¬ M.Block y z := fun h => hsep (hxy.trans h)
    exact (hxy.uniform_same_color hcz.symm hsep).2.mpr (hl z hcy hsepy)

def endpointPruning (M : ColoredOrder k) : ColoredOrder.Pruning M where
  ordinary x := ¬ IsFirst M x ∧ ¬ IsLast M x
  invariant hxy := and_congr (not_congr (isFirst_invariant hxy)) (not_congr (isLast_invariant hxy))

private theorem ordinary_has_later {k : Nat} {M : ColoredOrder k} (x : M.Domain)
    (ho : (endpointPruning M).ordinary x) :
    ∃ y, M.color x = M.color y ∧ ¬ M.Block x y ∧ M.lt x y := by
  classical
  have hnl : ¬ IsLast M x := ho.2
  exact Classical.byContradiction fun hno =>
    hnl fun y hcy hsep =>
      (ColoredOrder.comparable_of_other_block hcy.symm hsep).elim
        (fun hlt => False.elim (hno ⟨y, hcy.symm, hsep, hlt⟩)) id

private theorem ordinary_has_earlier {k : Nat} {M : ColoredOrder k} (x : M.Domain)
    (ho : (endpointPruning M).ordinary x) :
    ∃ y, M.color x = M.color y ∧ ¬ M.Block x y ∧ M.lt y x := by
  classical
  have hnf : ¬ IsFirst M x := ho.1
  exact Classical.byContradiction fun hno =>
    hnf fun y hcy hsep =>
      (ColoredOrder.comparable_of_other_block hcy.symm hsep).elim
        id (fun hlt => False.elim (hno ⟨y, hcy.symm, hsep, hlt⟩))

def InMark (M : ColoredOrder k) (m : Mark k) (x : M.Domain) : Prop :=
  M.color x = m.1 ∧ if m.2 then (IsLast M x ∧ ¬ IsFirst M x) else IsFirst M x

private theorem inMark_same_block {k : Nat} {M : ColoredOrder k} {m : Mark k} {x y : M.Domain}
    (hx : InMark M m x) (hy : InMark M m y) : M.Block x y := by
  classical
  exact Classical.byContradiction fun hsep => by
    have hc : M.color y = M.color x := hy.1.trans hx.1.symm
    cases hm : m.2
    · simp only [InMark, hm, Bool.false_eq_true, ite_false] at hx hy
      exact M.irrefl x (M.trans (hx.2 y hc hsep) (hy.2 x hc.symm (fun h => hsep h.symm)))
    · simp only [InMark, hm, ite_true] at hx hy
      exact M.irrefl x (M.trans (hy.2.1 x hc.symm (fun h => hsep h.symm)) (hx.2.1 y hc hsep))

private theorem inMark_invariant {k : Nat} {M : ColoredOrder k} {m : Mark k} {x y : M.Domain}
    (hxy : M.Block x y) :
    InMark M m x ↔ InMark M m y := by
  unfold InMark
  rw [hxy.color_eq]
  cases m.2
  · simp [isFirst_invariant hxy]
  · simp [isFirst_invariant hxy, isLast_invariant hxy]

/-- Equivalence relation collapsing each ordinary block to a single point while
keeping marked points distinct. -/
def CompRel (M : ColoredOrder k) (x y : M.Domain) : Prop :=
  ((endpointPruning M).ordinary x ∧ M.Block x y) ∨ x = y

private theorem compRel_refl {k : Nat} {M : ColoredOrder k} (x : M.Domain) : CompRel M x x :=
  Or.inr rfl

private theorem compRel_symm {k : Nat} {M : ColoredOrder k} {x y : M.Domain}
    (h : CompRel M x y) : CompRel M y x := by
  rcases h with ⟨ho, hb⟩ | rfl
  · exact Or.inl ⟨((endpointPruning M).invariant hb).mp ho, hb.symm⟩
  · exact Or.inr rfl

private theorem compRel_trans {k : Nat} {M : ColoredOrder k} {x y z : M.Domain}
    (hxy : CompRel M x y) (hyz : CompRel M y z) : CompRel M x z := by
  rcases hxy with ⟨ho, hb⟩ | rfl
  · rcases hyz with ⟨_, hb'⟩ | rfl
    · exact Or.inl ⟨ho, hb.trans hb'⟩
    · exact Or.inl ⟨ho, hb⟩
  · exact hyz

private def compSetoid (M : ColoredOrder k) : Setoid M.Domain where
  r := CompRel M
  iseqv := ⟨compRel_refl, compRel_symm, compRel_trans⟩

private theorem compRel_color_eq {k : Nat} {M : ColoredOrder k} {x y : M.Domain}
    (h : CompRel M x y) : M.color x = M.color y := by
  rcases h with ⟨_, hb⟩ | rfl
  · exact hb.color_eq
  · rfl

private def compLt (M : ColoredOrder k) (x y : M.Domain) : Prop :=
  ¬ CompRel M x y ∧ (endpointPruning M).Closed x y

private theorem compLt_congr {k : Nat} {M : ColoredOrder k} {x x' y y' : M.Domain}
    (hx : CompRel M x x') (hy : CompRel M y y') :
    compLt M x y ↔ compLt M x' y' := by
  have h1 : ∀ {a a' b b' : M.Domain}, CompRel M a a' → CompRel M b b' →
      compLt M a b → compLt M a' b' := by
    intro a a' b b' ha hb ⟨hneq, hcl⟩
    have hneq' : ¬ CompRel M a' b' := fun h =>
      hneq (compRel_trans ha (compRel_trans h (compRel_symm hb)))
    refine ⟨hneq', ?_⟩
    have hcl1 : (endpointPruning M).Closed a' b := by
      rcases ha with ⟨ho, hba⟩ | rfl
      · exact (endpointPruning M).closed_left hcl hba ho (fun h => hneq (Or.inl ⟨ho, h⟩))
      · exact hcl
    rcases hb with ⟨ho, hbb⟩ | rfl
    · have hsep : ¬ M.Block b a' := fun h =>
        hneq (compRel_trans ha (Or.inl ⟨((endpointPruning M).invariant h).mp ho, h.symm⟩))
      exact (endpointPruning M).closed_right hcl1 hbb ho hsep
    · exact hcl1
  exact ⟨h1 hx hy, h1 (compRel_symm hx) (compRel_symm hy)⟩

private theorem compLt_irrefl {k : Nat} {M : ColoredOrder k} (x : M.Domain) : ¬ compLt M x x :=
  fun h => h.1 (compRel_refl x)

private theorem compLt_trans {k : Nat} {M : ColoredOrder k} {x y z : M.Domain}
    (hxy : compLt M x y) (hyz : compLt M y z) : compLt M x z := by
  refine ⟨?_, .trans hxy.2 hyz.2⟩
  rintro (⟨ho, hxz⟩ | rfl)
  · have hsep : ¬ M.Block x y := fun h => hxy.1 (Or.inl ⟨ho, h⟩)
    have hzy : (endpointPruning M).Closed z y :=
      (endpointPruning M).closed_left hxy.2 hxz ho hsep
    exact M.irrefl z ((endpointPruning M).closed_suborder (.trans hzy hyz.2))
  · exact M.irrefl x ((endpointPruning M).closed_suborder (.trans hxy.2 hyz.2))

variable {I : NormalForm.Input} {M : ColoredOrder I.colors}

/-- All marked blocks of colors entangled with `c` that lie strictly below an
ordinary point `x` of color `c`. -/
private def markBelow (I : NormalForm.Input) (M : ColoredOrder I.colors)
    (x : M.Domain) (m : Mark I.colors) : Prop :=
  entangled I (M.color x) m.1 = true ∧ ∃ y, InMark M m y ∧ M.lt y x

private theorem entangled_total {hM : Models I M} {x y : M.Domain}
    (he : entangled I (M.color x) (M.color y) = true) :
    M.lt x y ∨ M.lt y x := by
  have he' : M.color x ≠ M.color y ∧
      (.b5b (M.color x) (M.color y) ∈ I.clauses ∨ .b5b (M.color y) (M.color x) ∈ I.clauses) :=
    of_decide_eq_true he
  rcases he'.2 with h | h
  · exact hM _ h x y rfl rfl
  · exact (hM _ h y x rfl rfl).symm

private theorem markBelow_invariant (hM : Models I M) {x x' : M.Domain} (h : M.Block x x')
    (m : Mark I.colors) : markBelow I M x m ↔ markBelow I M x' m := by
  unfold markBelow
  rw [h.color_eq]
  apply and_congr_right
  intro he
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  have htot : ∀ p, M.color p = M.color x → M.lt p y ∨ M.lt y p := by
    intro p hp
    have he' : entangled I (M.color p) (M.color y) = true := by
      rw [hp, h.color_eq, hy.1]; exact he
    exact entangled_total (hM := hM) he'
  exact (ColoredOrder.entangled_orientation h htot).2

private theorem markBelow_mono {x y : M.Domain} (hc : M.color x = M.color y) (hlt : M.lt x y)
    (m : Mark I.colors) (h : markBelow I M x m) : markBelow I M y m := by
  refine ⟨hc ▸ h.1, ?_⟩
  obtain ⟨z, hz, hzx⟩ := h.2
  exact ⟨z, hz, M.trans hzx hlt⟩

private def allMarks (k : Nat) : List (Mark k) :=
  (List.finRange k).flatMap fun c => [(c, false), (c, true)]

private theorem mem_allMarks {k : Nat} (m : Mark k) : m ∈ allMarks k := by
  rcases m with ⟨c, b⟩
  simp only [allMarks, List.mem_flatMap, List.mem_finRange, true_and]
  exact ⟨c, by cases b <;> simp⟩

private theorem length_allMarks (k : Nat) : (allMarks k).length = 2 * k := by
  unfold allMarks
  have : ∀ (xs : List (Fin k)), (xs.flatMap fun c => [(c, false), (c, true)]).length = 2 * xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih => simp [ih]; omega
  rw [this, List.length_finRange]

private theorem countP_le_of_imp {α : Type} {p q : α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, p x = true → q x = true) : xs.countP p ≤ xs.countP q := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have htail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases hp : p a
    · simp only [List.countP_cons, hp, Bool.false_eq_true, ite_false]
      cases q a <;> simp <;> omega
    · have hq := h a (List.mem_cons_self ..) hp
      simp [hp, hq]
      omega

private theorem countP_lt_of_imp_strict {α : Type} {p q : α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, p x = true → q x = true)
    (hstrict : ∃ x ∈ xs, q x = true ∧ p x = false) :
    xs.countP p < xs.countP q := by
  induction xs with
  | nil => rcases hstrict with ⟨_, hmem, _⟩; simp at hmem
  | cons a xs ih =>
    have htail_imp : ∀ x ∈ xs, p x = true → q x = true :=
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    rcases hstrict with ⟨w, hw, hqw, hpw⟩
    rcases List.mem_cons.mp hw with rfl | hw'
    · have hle := countP_le_of_imp htail_imp
      simp [hqw, hpw]
      omega
    · have hlt := ih htail_imp ⟨w, hw', hqw, hpw⟩
      cases hp : p a
      · simp only [List.countP_cons, hp, Bool.false_eq_true, ite_false]
        cases q a <;> simp <;> omega
      · have hq := h a (List.mem_cons_self ..) hp
        simp [hp, hq]
        omega

private noncomputable def stepIdx (I : NormalForm.Input) (M : ColoredOrder I.colors)
    (x : M.Domain) : Fin (2 * I.colors + 1) := by
  classical
  refine ⟨(allMarks I.colors).countP (fun m => decide (markBelow I M x m)), ?_⟩
  have hle := List.countP_le_length (p := fun m => decide (markBelow I M x m)) (l := allMarks I.colors)
  rw [length_allMarks] at hle
  omega

private theorem stepIdx_invariant (hM : Models I M) {x y : M.Domain} (h : M.Block x y) :
    stepIdx I M x = stepIdx I M y := by
  classical
  apply Fin.ext
  change (allMarks I.colors).countP (fun m => decide (markBelow I M x m)) =
    (allMarks I.colors).countP (fun m => decide (markBelow I M y m))
  congr 1
  funext m
  exact propext (markBelow_invariant hM h m) ▸ rfl

private theorem stepIdx_mono {x y : M.Domain} (hc : M.color x = M.color y) (hlt : M.lt x y) :
    (stepIdx I M x).val ≤ (stepIdx I M y).val := by
  classical
  change (allMarks I.colors).countP _ ≤ (allMarks I.colors).countP _
  apply countP_le_of_imp
  intro m _ hm
  exact decide_eq_true (markBelow_mono hc hlt m (of_decide_eq_true hm))

private theorem markBelow_eq_of_stepIdx_eq (hM : Models I M) {x y : M.Domain}
    (hc : M.color x = M.color y) (heq : stepIdx I M x = stepIdx I M y) (m : Mark I.colors) :
    markBelow I M x m ↔ markBelow I M y m := by
  classical
  by_cases hblk : M.Block x y
  · exact markBelow_invariant hM hblk m
  · rcases ColoredOrder.comparable_of_other_block hc hblk with hlt | hlt
    · constructor
      · exact markBelow_mono hc hlt m
      · intro hmy
        exact Classical.byContradiction fun hmx => by
          have hltc : (stepIdx I M x).val < (stepIdx I M y).val := by
            change (allMarks I.colors).countP _ < (allMarks I.colors).countP _
            apply countP_lt_of_imp_strict
            · intro w _ hw
              exact decide_eq_true (markBelow_mono hc hlt w (of_decide_eq_true hw))
            · exact ⟨m, mem_allMarks m, decide_eq_true hmy, decide_eq_false hmx⟩
          exact Nat.ne_of_lt hltc (congrArg Fin.val heq)
    · constructor
      · intro hmx
        exact Classical.byContradiction fun hmy => by
          have hltc : (stepIdx I M y).val < (stepIdx I M x).val := by
            change (allMarks I.colors).countP _ < (allMarks I.colors).countP _
            apply countP_lt_of_imp_strict
            · intro w _ hw
              exact decide_eq_true (markBelow_mono hc.symm hlt w (of_decide_eq_true hw))
            · exact ⟨m, mem_allMarks m, decide_eq_true hmx, decide_eq_false hmy⟩
          exact Nat.ne_of_lt hltc (congrArg Fin.val heq).symm
      · exact markBelow_mono hc.symm hlt m

private theorem lt_of_stepIdx_lt (hM : Models I M) {x y : M.Domain}
    (hc : M.color x = M.color y) (hlt : (stepIdx I M x).val < (stepIdx I M y).val) :
    M.lt x y := by
  by_cases hblk : M.Block x y
  · exfalso
    have heq := congrArg Fin.val (stepIdx_invariant hM hblk)
    omega
  · rcases ColoredOrder.comparable_of_other_block hc hblk with h | h
    · exact h
    · exfalso
      have hle := stepIdx_mono hc.symm h
      omega

private noncomputable def extractSpec (I : NormalForm.Input) (M : ColoredOrder I.colors) :
    BranchSpec I.colors := by
  classical
  refine {
    markDir := fun m₁ m₂ =>
      decide (∃ a b, InMark M m₁ a ∧ InMark M m₂ b ∧ M.lt a b)
    cutPos := fun c m =>
      match (List.finRange (2 * I.colors + 1)).find? (fun j =>
        decide (∃ x, M.color x = c ∧ (endpointPruning M).ordinary x ∧
          stepIdx I M x = j ∧ markBelow I M x m)) with
      | some j => ⟨j.val, by omega⟩
      | none => ⟨2 * I.colors + 1, by omega⟩
  }

private theorem extractSpec_cutPos_iff (hM : Models I M) {x : M.Domain}
    (ho : (endpointPruning M).ordinary x) (m : Mark I.colors) :
    ((extractSpec I M).cutPos (M.color x) m).val ≤ (stepIdx I M x).val ↔
      markBelow I M x m := by
  classical
  let p : Fin (2 * I.colors + 1) → Bool := fun j =>
    decide (∃ y, M.color y = M.color x ∧ (endpointPruning M).ordinary y ∧
      stepIdx I M y = j ∧ markBelow I M y m)
  change (match (List.finRange (2 * I.colors + 1)).find? p with
    | some j => (⟨j.val, _⟩ : Fin (2 * I.colors + 2))
    | none => ⟨2 * I.colors + 1, _⟩).val ≤ (stepIdx I M x).val ↔ _
  cases hfind : (List.finRange (2 * I.colors + 1)).find? p with
  | none =>
    simp only
    constructor
    · intro hle
      have hx := (stepIdx I M x).isLt
      omega
    · intro hmb
      have hfalse := List.find?_eq_none.mp hfind (stepIdx I M x) (List.mem_finRange _)
      have htrue : p (stepIdx I M x) = true :=
        decide_eq_true ⟨x, rfl, ho, rfl, hmb⟩
      simp [htrue] at hfalse
  | some j =>
    simp only
    have hpj : p j = true := List.find?_some hfind
    constructor
    · intro hle
      obtain ⟨y, hyc, _, hyj, hymb⟩ := of_decide_eq_true hpj
      by_cases heq : j = stepIdx I M x
      · exact (markBelow_eq_of_stepIdx_eq hM hyc (hyj.trans heq) m).mp hymb
      · have hlt : (stepIdx I M y).val < (stepIdx I M x).val := by
          rw [hyj]
          have : j.val ≠ (stepIdx I M x).val := fun h => heq (Fin.ext h)
          omega
        exact markBelow_mono hyc (lt_of_stepIdx_lt hM hyc hlt) m hymb
    · intro hmb
      have hpx : p (stepIdx I M x) = true := decide_eq_true ⟨x, rfl, ho, rfl, hmb⟩
      have hmin : ∀ i : Fin (2 * I.colors + 1), i.val < j.val → p i = false := by
        intro i hi
        have hlt_idx := List.find?_eq_some_iff_append.mp hfind
        rcases hlt_idx with ⟨_, pre, post, hsplit, hpre⟩
        have hlen_pre : pre.length = j.val := by
          have h1 : (List.finRange (2 * I.colors + 1))[pre.length]'(by rw [hsplit]; simp) = j := by
            simp [hsplit]
          have h2 : ((List.finRange (2 * I.colors + 1))[pre.length]'(by rw [hsplit]; simp)).val = pre.length := by
            simp
          rw [← h2, h1]
        have hget_i : (pre ++ j :: post)[i.val]'(by rw [← hsplit]; simp) = i := by
          simp [← hsplit]
        rw [List.getElem_append_left (by omega)] at hget_i
        have hres := hpre i (hget_i ▸ List.getElem_mem (by omega))
        cases hp : p i <;> simp [hp] at hres ⊢
      exact Classical.byContradiction fun hgt => by
        have hlt : (stepIdx I M x).val < j.val := by omega
        have hf := hmin (stepIdx I M x) hlt
        simp [hpx] at hf

private noncomputable def pointNewColor (I : NormalForm.Input) (M : ColoredOrder I.colors)
    (x : M.Domain) : NewColor I.colors := by
  classical
  if IsFirst M x then
    exact .marked (M.color x) false
  else if IsLast M x then
    exact .marked (M.color x) true
  else
    exact .ord (M.color x) (stepIdx I M x) (decide (∃ y, M.Block x y ∧ y ≠ x))

private theorem pointNewColor_orig (I : NormalForm.Input) (M : ColoredOrder I.colors)
    (x : M.Domain) : (pointNewColor I M x).orig = M.color x := by
  classical
  unfold pointNewColor
  split
  · rfl
  · split <;> rfl

private theorem pointNewColor_congr (hM : Models I M) {x y : M.Domain} (h : CompRel M x y) :
    pointNewColor I M x = pointNewColor I M y := by
  classical
  rcases h with ⟨ho, hblk⟩ | rfl
  · change ¬ IsFirst M x ∧ ¬ IsLast M x at ho
    have hnf_x : ¬ IsFirst M x := ho.1
    have hnl_x : ¬ IsLast M x := ho.2
    have hnf_y : ¬ IsFirst M y := (not_congr (isFirst_invariant hblk)).mp hnf_x
    have hnl_y : ¬ IsLast M y := (not_congr (isLast_invariant hblk)).mp hnl_x
    simp only [pointNewColor, hnf_x, hnl_x, hnf_y, hnl_y]
    have hmulti : (∃ z, M.Block x z ∧ z ≠ x) ↔ (∃ z, M.Block y z ∧ z ≠ y) := by
      constructor
      · rintro ⟨z, hz, hne⟩
        by_cases hyz : z = y
        · subst hyz; exact ⟨x, hblk.symm, Ne.symm hne⟩
        · exact ⟨z, hblk.symm.trans hz, hyz⟩
      · rintro ⟨z, hz, hne⟩
        by_cases hxz : z = x
        · subst hxz; exact ⟨y, hblk, Ne.symm hne⟩
        · exact ⟨z, hblk.trans hz, hxz⟩
    rw [hblk.color_eq, stepIdx_invariant hM hblk, propext hmulti]
  · rfl

private noncomputable def compressModel (hM : Models I M) :
    ColoredOrder (newColors I.colors) where
  Domain := Quotient (compSetoid M)
  nonempty := let ⟨x⟩ := M.nonempty; ⟨Quotient.mk (compSetoid M) x⟩
  color := Quotient.lift (fun x => NewColor.toFin (pointNewColor I M x))
    (fun _ _ h => congrArg NewColor.toFin (pointNewColor_congr hM h))
  lt := Quotient.lift₂ (compLt M)
    (fun _ _ _ _ ha hb => propext (compLt_congr ha hb))
  irrefl := Quotient.ind compLt_irrefl
  trans := fun {a b c} => Quotient.inductionOn₃ a b c fun _ _ _ hxy hyz => compLt_trans hxy hyz

private theorem quot_eq_iff {x y : M.Domain} :
    (Quotient.mk (compSetoid M) x = Quotient.mk (compSetoid M) y) ↔ CompRel M x y :=
  ⟨fun h => Quotient.exact (s := compSetoid M) h, fun h => Quotient.sound (s := compSetoid M) h⟩

private theorem retained_of_whole_block {x y : M.Domain}
    (hall : ∀ a b, (endpointPruning M).Choice x a → (endpointPruning M).Choice y b → M.lt a b) :
    compLt M x y := by
  have hlt : M.lt x y := hall x y ((endpointPruning M).choice_self x) ((endpointPruning M).choice_self y)
  refine ⟨?_, .single ⟨hlt, Or.inr hall⟩⟩
  rintro (⟨ho, hblk⟩ | rfl)
  · have := hall y y ⟨fun _ => hblk, fun hn => (hn ho).elim⟩ ((endpointPruning M).choice_self y)
    exact M.irrefl y this
  · exact M.irrefl x hlt

private theorem retained_same_color {x y : M.Domain} (hc : M.color x = M.color y)
    (hsep : ¬ M.Block x y) (hlt : M.lt x y) : compLt M x y := by
  refine ⟨?_, .single ((endpointPruning M).retained_of_same hlt hc)⟩
  rintro (⟨_, hblk⟩ | rfl)
  · exact hsep hblk
  · exact M.irrefl x hlt

private theorem mark_entangled_lt (hM : Models I M) {c₁ c₂ : Fin I.colors}
    (_hne : c₁ ≠ c₂) (hb5b : Clause.b5b c₁ c₂ ∈ I.clauses ∨ Clause.b5b c₂ c₁ ∈ I.clauses)
    {m₁ m₂ : Mark I.colors} (hm₁ : m₁.1 = c₁) (hm₂ : m₂.1 = c₂)
    {x y : M.Domain} (hx : InMark M m₁ x) (hy : InMark M m₂ y) :
    (orientedMarkDir (extractSpec I M) m₁ m₂ = true → compLt M x y) ∧
    (orientedMarkDir (extractSpec I M) m₁ m₂ = false → compLt M y x) := by
  classical
  have htot : ∀ a b, InMark M m₁ a → InMark M m₂ b → M.lt a b ∨ M.lt b a := by
    intro a b ha hb
    have hca : M.color a = c₁ := ha.1.trans hm₁
    have hcb : M.color b = c₂ := hb.1.trans hm₂
    rcases hb5b with h | h
    · exact hM _ h a b hca hcb
    · exact (hM _ h b a hcb hca).symm
  have hunif : ∀ a b, InMark M m₁ a → InMark M m₂ b →
      (M.lt a b ↔ M.lt x y) ∧ (M.lt b a ↔ M.lt y x) := by
    intro a b ha hb
    have hba : M.Block a x := inMark_same_block ha hx
    have hbb : M.Block b y := inMark_same_block hb hy
    have h1 := ColoredOrder.entangled_orientation hba
      (fun p hp => by
        have hp' : M.color p = c₁ := hp.trans (ha.1.trans hm₁)
        have hy' : M.color y = c₂ := hy.1.trans hm₂
        rcases hb5b with h | h
        · exact hM _ h p y hp' hy'
        · exact (hM _ h y p hy' hp').symm)
    have h2 := ColoredOrder.entangled_orientation hbb
      (fun p hp => by
        have hp' : M.color p = c₂ := hp.trans (hb.1.trans hm₂)
        have ha' : M.color a = c₁ := ha.1.trans hm₁
        rcases hb5b with h | h
        · exact (hM _ h a p ha' hp').symm
        · exact hM _ h p a hp' ha')
    exact ⟨h2.2.trans h1.1, h2.1.trans h1.2⟩
  have hno_x : ¬ (endpointPruning M).ordinary x := by
    rintro ⟨h1, h2⟩
    cases hm : m₁.2 <;> simp [InMark, hm] at hx
    · exact h1 hx.2
    · exact h2 hx.2.1
  have hno_y : ¬ (endpointPruning M).ordinary y := by
    rintro ⟨h1, h2⟩
    cases hm : m₂.2 <;> simp [InMark, hm] at hy
    · exact h1 hy.2
    · exact h2 hy.2.1
  have hlift : ∀ {u v : M.Domain}, ¬ (endpointPruning M).ordinary u →
      ¬ (endpointPruning M).ordinary v → M.lt u v → compLt M u v := by
    intro u v hu hv hlt
    apply retained_of_whole_block
    intro a b ha hb
    rw [← ha.2 hu, ← hb.2 hv]
    exact hlt
  have hxy_or_yx := htot x y hx hy
  constructor
  · intro hd
    unfold orientedMarkDir at hd
    by_cases hltc : m₁.1.val < m₂.1.val
    · simp only [hltc, ite_true, extractSpec, decide_eq_true_eq] at hd
      obtain ⟨a, b, ha, hb, hab⟩ := hd
      exact hlift hno_x hno_y ((hunif a b ha hb).1.mp hab)
    · simp only [hltc, ite_false, Bool.not_eq_true', extractSpec, decide_eq_false_iff_not] at hd
      rcases hxy_or_yx with h | h
      · exact hlift hno_x hno_y h
      · exact False.elim (hd ⟨y, x, hy, hx, h⟩)
  · intro hd
    unfold orientedMarkDir at hd
    by_cases hltc : m₁.1.val < m₂.1.val
    · simp only [hltc, ite_true, extractSpec, decide_eq_false_iff_not] at hd
      rcases hxy_or_yx with h | h
      · exact False.elim (hd ⟨x, y, hx, hy, h⟩)
      · exact hlift hno_y hno_x h
    · simp only [hltc, ite_false, Bool.not_eq_false', extractSpec, decide_eq_true_eq] at hd
      obtain ⟨a, b, ha, hb, hab⟩ := hd
      exact hlift hno_y hno_x ((hunif b a hb ha).2.mp hab)

private theorem ord_mark_entangled_lt (hM : Models I M) {c₁ c₂ : Fin I.colors}
    (hne : c₁ ≠ c₂) (hb5b : Clause.b5b c₁ c₂ ∈ I.clauses ∨ Clause.b5b c₂ c₁ ∈ I.clauses)
    {m₂ : Mark I.colors} (hm₂ : m₂.1 = c₂)
    {x y : M.Domain} (hcx : M.color x = c₁) (hox : (endpointPruning M).ordinary x)
    (hy : InMark M m₂ y) :
    (((extractSpec I M).cutPos c₁ m₂).val ≤ (stepIdx I M x).val → compLt M y x) ∧
    (¬ ((extractSpec I M).cutPos c₁ m₂).val ≤ (stepIdx I M x).val → compLt M x y) := by
  have he : entangled I (M.color x) m₂.1 = true := by
    rw [hcx, hm₂]
    exact decide_eq_true ⟨hne, hb5b⟩
  have hno_y : ¬ (endpointPruning M).ordinary y := by
    rintro ⟨h1, h2⟩
    cases hm : m₂.2 <;> simp [InMark, hm] at hy
    · exact h1 hy.2
    · exact h2 hy.2.1
  have htot : ∀ p, M.color p = M.color x → M.lt p y ∨ M.lt y p := by
    intro p hp
    have hp' : M.color p = c₁ := hp.trans hcx
    have hy' : M.color y = c₂ := hy.1.trans hm₂
    rcases hb5b with h | h
    · exact hM _ h p y hp' hy'
    · exact (hM _ h y p hy' hp').symm
  have hcut := extractSpec_cutPos_iff hM hox m₂
  rw [hcx] at hcut
  constructor
  · intro hle
    have hmb := hcut.mp hle
    obtain ⟨y', hy', hy'x⟩ := hmb.2
    have hblk_y : M.Block y' y := inMark_same_block hy' hy
    have htot_y : ∀ p, M.color p = M.color y' → M.lt p x ∨ M.lt x p := by
      intro p hp
      have hp' : M.color p = c₂ := hp.trans (hy'.1.trans hm₂)
      rcases hb5b with h | h
      · exact (hM _ h x p hcx hp').symm
      · exact hM _ h p x hp' hcx
    have hyx : M.lt y x := (ColoredOrder.entangled_orientation hblk_y htot_y).1.mp hy'x
    apply retained_of_whole_block
    intro a b ha hb
    rw [← ha.2 hno_y]
    exact (ColoredOrder.entangled_orientation (hb.1 hox) htot).2.mp hyx
  · intro hgt
    have hnmb : ¬ markBelow I M x m₂ := fun h => hgt (hcut.mpr h)
    have hxy : M.lt x y := by
      rcases htot x rfl with h | h
      · exact h
      · exact False.elim (hnmb ⟨he, y, hy, h⟩)
    apply retained_of_whole_block
    intro a b ha hb
    rw [← hb.2 hno_y]
    exact (ColoredOrder.entangled_orientation (ha.1 hox) htot).1.mp hxy

private theorem noOrd_implies_no_ordinary (hM : Models I M) {c : Fin I.colors}
    (hno : noOrd I c = true) (x : M.Domain) (hx : M.color x = c) :
    IsFirst M x := by
  unfold noOrd forbidSelf at hno
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hno
  rcases hno with (hb2b | hb3 | hb5b) | (hb1 | hb2a | hb4)
  · exact False.elim ((hM _ hb2b x x hx hx).1 rfl)
  · exact False.elim (M.irrefl x (hM _ hb3 x x hx hx))
  · exact False.elim ((hM _ hb5b x x hx hx).elim (M.irrefl x) (M.irrefl x))
  · intro y hy hsep
    exact False.elim (hsep (hM _ hb1 x y hx (hy.trans hx) ▸ .refl x))
  · intro y hy hsep
    by_cases heq : x = y
    · exact False.elim (hsep (heq ▸ .refl x))
    · exact False.elim (hsep (.cons ⟨hy.symm, hM _ hb2a x y hx (hy.trans hx) heq⟩ (.refl _)))
  · intro y hy hsep
    by_cases heq : x = y
    · exact False.elim (hsep (heq ▸ .refl x))
    · exact False.elim (hsep (.cons ⟨hy.symm, heq,
        hM _ hb4 x y hx (hy.trans hx), hM _ hb4 y x (hy.trans hx) hx⟩ (.refl _)))

private theorem compressModel_models (hM : Models I M) :
    Models (buildInput I (extractSpec I M)) (compressModel hM) := by
  classical
  change ∀ cl : Clause (newColors I.colors),
    cl ∈ structuralClauses I ++ I.clauses.flatMap (translateClause I (extractSpec I M)) →
    NormalForm.Holds (compressModel hM) cl
  have hcol_eq : ∀ (x : M.Domain) (nc : NewColor I.colors),
      (compressModel hM).color (Quotient.mk (compSetoid M) x) = NewColor.toFin nc ↔
        pointNewColor I M x = nc := by
    intro x nc
    change NewColor.toFin (pointNewColor I M x) = NewColor.toFin nc ↔ _
    exact ⟨NewColor.toFin_injective, congrArg NewColor.toFin⟩
  have horig_mk : ∀ x : M.Domain,
      (NewColor.ofFin ((compressModel hM).color (Quotient.mk (compSetoid M) x))).orig = M.color x := by
    intro x
    change (NewColor.ofFin (NewColor.toFin (pointNewColor I M x))).orig = M.color x
    rw [NewColor.ofFin_toFin, pointNewColor_orig]
  have hcol_orig : ∀ {x : M.Domain} {t : Fin (newColors I.colors)},
      (compressModel hM).color (Quotient.mk (compSetoid M) x) = t →
      M.color x = (NewColor.ofFin t).orig := by
    intro x t hx
    rw [← horig_mk x, hx]
  have hmarked_false : ∀ {x : M.Domain} {c : Fin I.colors},
      pointNewColor I M x = .marked c false → InMark M (c, false) x := by
    intro x c h
    unfold pointNewColor at h
    split at h
    · cases h; exact ⟨rfl, ‹IsFirst M x›⟩
    · split at h <;> cases h
  have hmarked_true : ∀ {x : M.Domain} {c : Fin I.colors},
      pointNewColor I M x = .marked c true → InMark M (c, true) x := by
    intro x c h
    unfold pointNewColor at h
    split at h
    · cases h
    · split at h
      · cases h; exact ⟨rfl, ‹IsLast M x›, ‹¬ IsFirst M x›⟩
      · cases h
  have hmarked_of : ∀ {x : M.Domain} {m : Mark I.colors},
      (compressModel hM).color (Quotient.mk (compSetoid M) x) = NewColor.toFin (.marked m.1 m.2) →
      InMark M m x := by
    intro x ⟨c, b⟩ hx
    cases b
    · exact hmarked_false ((hcol_eq x _).mp hx)
    · exact hmarked_true ((hcol_eq x _).mp hx)
  have hord_of : ∀ {x : M.Domain} {c : Fin I.colors} {j b},
      pointNewColor I M x = .ord c j b →
      M.color x = c ∧ (endpointPruning M).ordinary x ∧ stepIdx I M x = j ∧
        decide (∃ y, M.Block x y ∧ y ≠ x) = b := by
    intro x c j b h
    unfold pointNewColor at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ⟨rfl, show ¬ IsFirst M x ∧ ¬ IsLast M x from ⟨‹_›, ‹_›⟩, rfl, rfl⟩
  intro cl hcl
  rcases List.mem_append.mp hcl with hstruct | htrans
  · dsimp only [structuralClauses] at hstruct
    rcases List.mem_append.mp hstruct with hordChains | hperColor
    · -- Every ordinary representative is a chain (B5a).
      simp only [List.mem_filterMap, List.mem_finRange, true_and] at hordChains
      rcases hordChains with ⟨t, ht⟩
      split at ht
      · rename_i hio
        cases ht
        refine Quotient.ind fun x => Quotient.ind fun y hx hy hne => ?_
        have hpx : pointNewColor I M x = NewColor.ofFin t := by
          rw [← hcol_eq, NewColor.toFin_ofFin]; exact hx
        have hpy : pointNewColor I M y = NewColor.ofFin t := by
          rw [← hcol_eq, NewColor.toFin_ofFin]; exact hy
        cases hnc : NewColor.ofFin t with
        | marked _ _ => simp [hnc, NewColor.isOrd] at hio
        | ord c j b =>
          rw [hnc] at hpx hpy
          obtain ⟨hcx, hox, _, _⟩ := hord_of hpx
          obtain ⟨hcy, _, _, _⟩ := hord_of hpy
          have hsep : ¬ M.Block x y := fun hb => hne (quot_eq_iff.mpr (Or.inl ⟨hox, hb⟩))
          rcases ColoredOrder.comparable_of_other_block (hcx.trans hcy.symm) hsep with h | h
          · exact Or.inl (retained_same_color (hcx.trans hcy.symm) hsep h)
          · exact Or.inr (retained_same_color (hcy.trans hcx.symm) (fun hb => hsep hb.symm) h)
      · simp at ht
    · -- Per-color structural clauses.
      simp only [List.mem_flatMap, List.mem_finRange, true_and] at hperColor
      rcases hperColor with ⟨c, hc⟩
      dsimp only [perColorClauses] at hc
      simp only [List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | (((hordList | hstepOrders) | hforbidOrd) | hforbidMulti)
      · -- b3 first last
        refine Quotient.ind fun x => Quotient.ind fun y hx hy => ?_
        have hx' := hmarked_false ((hcol_eq x _).mp hx)
        have hy' := hmarked_true ((hcol_eq y _).mp hy)
        have hsep : ¬ M.Block x y := fun h => hy'.2.2 ((isFirst_invariant h).mp hx'.2)
        exact retained_same_color (hx'.1.trans hy'.1.symm) hsep (hx'.2 y (hy'.1.trans hx'.1.symm) hsep)
      · -- ordList: b3 f s, b3 f m, b3 s l, b3 m l, b5b s m
        simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
          List.not_mem_nil, or_false] at hordList
        rcases hordList with ⟨j, rfl | rfl | rfl | rfl | rfl⟩
        · refine Quotient.ind fun x => Quotient.ind fun y hx hy => ?_
          have hx' := hmarked_false ((hcol_eq x _).mp hx)
          obtain ⟨hcy, hoy, _, _⟩ := hord_of ((hcol_eq y _).mp hy)
          have hsep : ¬ M.Block x y := fun h => hoy.1 ((isFirst_invariant h).mp hx'.2)
          exact retained_same_color (hx'.1.trans hcy.symm) hsep (hx'.2 y (hcy.trans hx'.1.symm) hsep)
        · refine Quotient.ind fun x => Quotient.ind fun y hx hy => ?_
          have hx' := hmarked_false ((hcol_eq x _).mp hx)
          obtain ⟨hcy, hoy, _, _⟩ := hord_of ((hcol_eq y _).mp hy)
          have hsep : ¬ M.Block x y := fun h => hoy.1 ((isFirst_invariant h).mp hx'.2)
          exact retained_same_color (hx'.1.trans hcy.symm) hsep (hx'.2 y (hcy.trans hx'.1.symm) hsep)
        · refine Quotient.ind fun x => Quotient.ind fun y hx hy => ?_
          obtain ⟨hcx, hox, _, _⟩ := hord_of ((hcol_eq x _).mp hx)
          have hy' := hmarked_true ((hcol_eq y _).mp hy)
          have hsep : ¬ M.Block x y := fun h => hox.2 ((isLast_invariant h).mpr hy'.2.1)
          exact retained_same_color (hcx.trans hy'.1.symm) hsep (hy'.2.1 x (hcx.trans hy'.1.symm) (fun h => hsep h.symm))
        · refine Quotient.ind fun x => Quotient.ind fun y hx hy => ?_
          obtain ⟨hcx, hox, _, _⟩ := hord_of ((hcol_eq x _).mp hx)
          have hy' := hmarked_true ((hcol_eq y _).mp hy)
          have hsep : ¬ M.Block x y := fun h => hox.2 ((isLast_invariant h).mpr hy'.2.1)
          exact retained_same_color (hcx.trans hy'.1.symm) hsep (hy'.2.1 x (hcx.trans hy'.1.symm) (fun h => hsep h.symm))
        · refine Quotient.ind fun x => Quotient.ind fun y hx hy => ?_
          obtain ⟨hcx, hox, _, hbx⟩ := hord_of ((hcol_eq x _).mp hx)
          obtain ⟨hcy, hoy, _, hby⟩ := hord_of ((hcol_eq y _).mp hy)
          have hsep : ¬ M.Block x y := by
            intro hb
            have heq := pointNewColor_congr hM (Or.inl ⟨hox, hb⟩)
            rw [(hcol_eq x _).mp hx, (hcol_eq y _).mp hy] at heq
            cases heq
          rcases ColoredOrder.comparable_of_other_block (hcx.trans hcy.symm) hsep with h | h
          · exact Or.inl (retained_same_color (hcx.trans hcy.symm) hsep h)
          · exact Or.inr (retained_same_color (hcy.trans hcx.symm) (fun hb => hsep hb.symm) h)
      · -- stepOrders: j₁ < j₂ → b3
        simp only [List.mem_flatMap, List.mem_finRange, true_and] at hstepOrders
        rcases hstepOrders with ⟨j₁, j₂, hj⟩
        split at hj
        · rename_i hlt
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          have hstep : ∀ {b₁ b₂ : Bool},
              NormalForm.Holds (compressModel hM)
                (.b3 (NewColor.toFin (.ord c j₁ b₁)) (NewColor.toFin (.ord c j₂ b₂))) := by
            intro b₁ b₂
            refine Quotient.ind fun x => Quotient.ind fun y hx hy => ?_
            obtain ⟨hcx, _, hjx, _⟩ := hord_of ((hcol_eq x _).mp hx)
            obtain ⟨hcy, _, hjy, _⟩ := hord_of ((hcol_eq y _).mp hy)
            have hlt_xy : M.lt x y := lt_of_stepIdx_lt hM (hcx.trans hcy.symm) (by rw [hjx, hjy]; exact hlt)
            have hsep : ¬ M.Block x y := by
              intro hb
              have heq := congrArg Fin.val (stepIdx_invariant hM hb)
              rw [hjx, hjy] at heq; omega
            exact retained_same_color (hcx.trans hcy.symm) hsep hlt_xy
          rcases hj with rfl | rfl | rfl | rfl <;> exact hstep
        · simp at hj
      · -- forbidOrd
        split at hforbidOrd
        · rename_i hno
          simp only [List.mem_cons, List.mem_map] at hforbidOrd
          rcases hforbidOrd with rfl | ⟨t, ht, rfl⟩
          · refine Quotient.ind fun x => Quotient.ind fun _ hx _ => ?_
            have hx' := hmarked_true ((hcol_eq x _).mp hx)
            exact False.elim (hx'.2.2 (noOrd_implies_no_ordinary hM hno x hx'.1))
          · refine Quotient.ind fun x => Quotient.ind fun _ hx _ => ?_
            have hpx : pointNewColor I M x = NewColor.ofFin t := by
              rw [← hcol_eq, NewColor.toFin_ofFin]; exact hx
            have ht' := mem_allOrdOfOrig.mp ht
            cases hnc : NewColor.ofFin t with
            | marked _ _ => simp [hnc, NewColor.isOrd] at ht'
            | ord c' j b =>
              rw [hnc] at hpx
              obtain ⟨hcx, hox, _, _⟩ := hord_of hpx
              have hc' : c' = c := by simpa [hnc, NewColor.orig] using ht'.1
              exact False.elim (hox.1 (noOrd_implies_no_ordinary hM hno x (hcx.trans hc')))
        · simp at hforbidOrd
      · -- forbidMulti
        split at hforbidMulti
        · rename_i hnoM
          simp only [List.mem_map, List.mem_finRange, true_and] at hforbidMulti
          rcases hforbidMulti with ⟨j, rfl⟩
          refine Quotient.ind fun x => Quotient.ind fun _ hx _ => ?_
          obtain ⟨hcx, hox, _, hmulti⟩ := hord_of ((hcol_eq x _).mp hx)
          unfold noMultiOrd at hnoM
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hnoM
          rcases hnoM with hno | hb5a
          · exact False.elim (hox.1 (noOrd_implies_no_ordinary hM hno x hcx))
          · obtain ⟨y, hblk, hne⟩ := of_decide_eq_true hmulti
            cases hblk with
            | refl => exact False.elim (hne rfl)
            | cons hstep _ =>
              rcases hM _ hb5a x _ hcx (hstep.1.symm.trans hcx) hstep.2.1 with h | h
              · exact False.elim (hstep.2.2.1 h)
              · exact False.elim (hstep.2.2.2 h)
        · simp at hforbidMulti
  · -- Translated clauses from I.clauses.
    simp only [List.mem_flatMap] at htrans
    rcases htrans with ⟨origCl, horig, hcl⟩
    cases origCl with
    | b1 c =>
      simp only [translateClause, List.mem_cons, List.not_mem_nil, or_false] at hcl
      subst hcl
      refine Quotient.ind fun x => Quotient.ind fun y hx hy => ?_
      have hx' := hmarked_false ((hcol_eq x _).mp hx)
      have hy' := hmarked_false ((hcol_eq y _).mp hy)
      exact Quotient.sound (Or.inr (hM _ horig x y hx'.1 hy'.1))
    | b2a c =>
      simp only [translateClause, List.mem_cons, List.not_mem_nil, or_false] at hcl
      subst hcl
      refine Quotient.ind fun x => Quotient.ind fun y hx hy hne => ?_
      have hx' := hmarked_false ((hcol_eq x _).mp hx)
      have hy' := hmarked_false ((hcol_eq y _).mp hy)
      have hne' : x ≠ y := fun h => hne (h ▸ rfl)
      have hinc := hM _ horig x y hx'.1 hy'.1 hne'
      exact ⟨hne, fun h => hinc.2.1 ((endpointPruning M).closed_suborder h.2),
        fun h => hinc.2.2 ((endpointPruning M).closed_suborder h.2)⟩
    | b2b c₁ c₂ =>
      simp only [translateClause] at hcl
      split at hcl
      · rename_i heq
        subst heq
        simp only [List.mem_map] at hcl
        rcases hcl with ⟨t, ht, rfl⟩
        refine Quotient.ind fun x => Quotient.ind fun _ hx _ => ?_
        have hcx : M.color x = c₁ := (hcol_orig hx).trans (mem_allOfOrig.mp ht)
        exact False.elim ((hM _ horig x x hcx hcx).1 rfl)
      · rename_i hne
        simp only [List.mem_flatMap, List.mem_map] at hcl
        rcases hcl with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
        refine Quotient.ind fun x => Quotient.ind fun y hx hy => ?_
        have hcx : M.color x = c₁ := (hcol_orig hx).trans (mem_allOfOrig.mp ht₁)
        have hcy : M.color y = c₂ := (hcol_orig hy).trans (mem_allOfOrig.mp ht₂)
        have hinc := hM _ horig x y hcx hcy
        exact ⟨fun h => hne (hcx.symm.trans ((compRel_color_eq (quot_eq_iff.mp h)).trans hcy)),
          fun h => hinc.2.1 ((endpointPruning M).closed_suborder h.2),
          fun h => hinc.2.2 ((endpointPruning M).closed_suborder h.2)⟩
    | b3 c₁ c₂ =>
      simp only [translateClause, List.mem_flatMap, List.mem_map] at hcl
      rcases hcl with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
      refine Quotient.ind fun x => Quotient.ind fun y hx hy => ?_
      have hcx : M.color x = c₁ := (hcol_orig hx).trans (mem_allOfOrig.mp ht₁)
      have hcy : M.color y = c₂ := (hcol_orig hy).trans (mem_allOfOrig.mp ht₂)
      apply retained_of_whole_block
      intro a b ha hb
      have hca : M.color a = c₁ := by
        by_cases ho : (endpointPruning M).ordinary x
        · exact (ha.1 ho).color_eq.symm.trans hcx
        · rw [← ha.2 ho]; exact hcx
      have hcb : M.color b = c₂ := by
        by_cases ho : (endpointPruning M).ordinary y
        · exact (hb.1 ho).color_eq.symm.trans hcy
        · rw [← hb.2 ho]; exact hcy
      exact hM _ horig a b hca hcb
    | b4 c₁ c₂ =>
      simp only [translateClause] at hcl
      split at hcl
      · rename_i heq
        subst heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
        subst hcl
        refine Quotient.ind fun x => Quotient.ind fun y hx hy hlt => ?_
        have hx' := hmarked_false ((hcol_eq x _).mp hx)
        have hy' := hmarked_false ((hcol_eq y _).mp hy)
        exact hM _ horig x y hx'.1 hy'.1 ((endpointPruning M).closed_suborder hlt.2)
      · simp only [List.mem_flatMap, List.mem_map] at hcl
        rcases hcl with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
        refine Quotient.ind fun x => Quotient.ind fun y hx hy hlt => ?_
        have hcx : M.color x = c₁ := (hcol_orig hx).trans (mem_allOfOrig.mp ht₁)
        have hcy : M.color y = c₂ := (hcol_orig hy).trans (mem_allOfOrig.mp ht₂)
        exact hM _ horig x y hcx hcy ((endpointPruning M).closed_suborder hlt.2)
    | b5a c =>
      simp only [translateClause, List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl
      · refine Quotient.ind fun x => Quotient.ind fun y hx hy hne => ?_
        have hx' := hmarked_false ((hcol_eq x _).mp hx)
        have hy' := hmarked_false ((hcol_eq y _).mp hy)
        have hne' : x ≠ y := fun h => hne (h ▸ rfl)
        rcases hM _ horig x y hx'.1 hy'.1 hne' with h | h
        · exact Or.inl ⟨fun hc => hne (quot_eq_iff.mpr hc),
            .single ((endpointPruning M).retained_of_same h (hx'.1.trans hy'.1.symm))⟩
        · exact Or.inr ⟨fun hc => hne (quot_eq_iff.mpr hc).symm,
            .single ((endpointPruning M).retained_of_same h (hy'.1.trans hx'.1.symm))⟩
      · refine Quotient.ind fun x => Quotient.ind fun y hx hy hne => ?_
        have hx' := hmarked_true ((hcol_eq x _).mp hx)
        have hy' := hmarked_true ((hcol_eq y _).mp hy)
        have hne' : x ≠ y := fun h => hne (h ▸ rfl)
        rcases hM _ horig x y hx'.1 hy'.1 hne' with h | h
        · exact Or.inl ⟨fun hc => hne (quot_eq_iff.mpr hc),
            .single ((endpointPruning M).retained_of_same h (hx'.1.trans hy'.1.symm))⟩
        · exact Or.inr ⟨fun hc => hne (quot_eq_iff.mpr hc).symm,
            .single ((endpointPruning M).retained_of_same h (hy'.1.trans hx'.1.symm))⟩
    | b5b c₁ c₂ =>
      dsimp only [translateClause] at hcl
      split at hcl
      · rename_i heq
        subst heq
        simp only [List.mem_map] at hcl
        rcases hcl with ⟨t, ht, rfl⟩
        refine Quotient.ind fun x => Quotient.ind fun _ hx _ => ?_
        have hcx : M.color x = c₁ := (hcol_orig hx).trans (mem_allOfOrig.mp ht)
        exact False.elim ((hM _ horig x x hcx hcx).elim (M.irrefl x) (M.irrefl x))
      · rename_i hne
        simp only [List.mem_append] at hcl
        rcases hcl with ((hmm | hom) | hmo) | hoo
        · simp only [List.mem_flatMap, List.mem_map] at hmm
          rcases hmm with ⟨m₁, hm₁, m₂, hm₂, hcl⟩
          have hm₁' : m₁.1 = c₁ := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm₁
            rcases hm₁ with rfl | rfl <;> rfl
          have hm₂' : m₂.1 = c₂ := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm₂
            rcases hm₂ with rfl | rfl <;> rfl
          cases hd : orientedMarkDir (extractSpec I M) m₁ m₂
          · simp only [hd, Bool.false_eq_true, ite_false] at hcl
            subst hcl
            refine Quotient.ind fun y => Quotient.ind fun x hy hx => ?_
            exact (mark_entangled_lt hM hne (Or.inl horig) hm₁' hm₂' (hmarked_of hx) (hmarked_of hy)).2 hd
          · simp only [hd, ite_true] at hcl
            subst hcl
            refine Quotient.ind fun x => Quotient.ind fun y hx hy => ?_
            exact (mark_entangled_lt hM hne (Or.inl horig) hm₁' hm₂' (hmarked_of hx) (hmarked_of hy)).1 hd
        · simp only [List.mem_flatMap, List.mem_finRange, true_and] at hom
          rcases hom with ⟨j, m₂, hm₂, hcl⟩
          have hm₂' : m₂.1 = c₂ := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm₂
            rcases hm₂ with rfl | rfl <;> rfl
          by_cases hle : ((extractSpec I M).cutPos c₁ m₂).val ≤ j.val
          · simp only [hle, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hcl
            have hstep : ∀ {b : Bool},
                NormalForm.Holds (compressModel hM)
                  (.b3 (NewColor.toFin (.marked m₂.1 m₂.2)) (NewColor.toFin (.ord c₁ j b))) := by
              intro b
              refine Quotient.ind fun y => Quotient.ind fun x hy hx => ?_
              obtain ⟨hcx, hox, hjx, _⟩ := hord_of ((hcol_eq x _).mp hx)
              exact (ord_mark_entangled_lt hM hne (Or.inl horig) hm₂' hcx hox (hmarked_of hy)).1 (hjx ▸ hle)
            rcases hcl with rfl | rfl <;> exact hstep
          · simp only [hle, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hcl
            have hstep : ∀ {b : Bool},
                NormalForm.Holds (compressModel hM)
                  (.b3 (NewColor.toFin (.ord c₁ j b)) (NewColor.toFin (.marked m₂.1 m₂.2))) := by
              intro b
              refine Quotient.ind fun x => Quotient.ind fun y hx hy => ?_
              obtain ⟨hcx, hox, hjx, _⟩ := hord_of ((hcol_eq x _).mp hx)
              exact (ord_mark_entangled_lt hM hne (Or.inl horig) hm₂' hcx hox (hmarked_of hy)).2 (hjx ▸ hle)
            rcases hcl with rfl | rfl <;> exact hstep
        · simp only [List.mem_flatMap, List.mem_finRange, true_and] at hmo
          rcases hmo with ⟨m₁, hm₁, j, hcl⟩
          have hm₁' : m₁.1 = c₁ := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm₁
            rcases hm₁ with rfl | rfl <;> rfl
          by_cases hle : ((extractSpec I M).cutPos c₂ m₁).val ≤ j.val
          · simp only [hle, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hcl
            have hstep : ∀ {b : Bool},
                NormalForm.Holds (compressModel hM)
                  (.b3 (NewColor.toFin (.marked m₁.1 m₁.2)) (NewColor.toFin (.ord c₂ j b))) := by
              intro b
              refine Quotient.ind fun x => Quotient.ind fun y hx hy => ?_
              obtain ⟨hcy, hoy, hjy, _⟩ := hord_of ((hcol_eq y _).mp hy)
              exact (ord_mark_entangled_lt hM (Ne.symm hne) (Or.inr horig) hm₁' hcy hoy (hmarked_of hx)).1 (hjy ▸ hle)
            rcases hcl with rfl | rfl <;> exact hstep
          · simp only [hle, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hcl
            have hstep : ∀ {b : Bool},
                NormalForm.Holds (compressModel hM)
                  (.b3 (NewColor.toFin (.ord c₂ j b)) (NewColor.toFin (.marked m₁.1 m₁.2))) := by
              intro b
              refine Quotient.ind fun y => Quotient.ind fun x hy hx => ?_
              obtain ⟨hcy, hoy, hjy, _⟩ := hord_of ((hcol_eq y _).mp hy)
              exact (ord_mark_entangled_lt hM (Ne.symm hne) (Or.inr horig) hm₁' hcy hoy (hmarked_of hx)).2 (hjy ▸ hle)
            rcases hcl with rfl | rfl <;> exact hstep
        · simp only [List.mem_flatMap, List.mem_map] at hoo
          rcases hoo with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
          refine Quotient.ind fun x => Quotient.ind fun y hx hy => ?_
          have hcx : M.color x = c₁ := (hcol_orig hx).trans (mem_allOrdOfOrig.mp ht₁).1
          have hcy : M.color y = c₂ := (hcol_orig hy).trans (mem_allOrdOfOrig.mp ht₂).1
          rcases hM _ horig x y hcx hcy with h | h
          · left
            apply retained_of_whole_block
            intro a b ha hb
            have hba : M.Block x a := by
              by_cases ho : (endpointPruning M).ordinary x
              · exact ha.1 ho
              · rw [← ha.2 ho]; exact .refl x
            have hbb : M.Block y b := by
              by_cases ho : (endpointPruning M).ordinary y
              · exact hb.1 ho
              · rw [← hb.2 ho]; exact .refl y
            have h1 := (ColoredOrder.entangled_orientation hba
              (fun p hp => hM _ horig p y (hp.trans hcx) hcy)).1.mp h
            exact (ColoredOrder.entangled_orientation hbb
              (fun p hp => (hM _ horig a p (hba.color_eq.symm.trans hcx) (hp.trans hcy)).symm)).2.mp h1
          · right
            apply retained_of_whole_block
            intro b a hb ha
            have hba : M.Block x a := by
              by_cases ho : (endpointPruning M).ordinary x
              · exact ha.1 ho
              · rw [← ha.2 ho]; exact .refl x
            have hbb : M.Block y b := by
              by_cases ho : (endpointPruning M).ordinary y
              · exact hb.1 ho
              · rw [← hb.2 ho]; exact .refl y
            have h1 := (ColoredOrder.entangled_orientation hbb
              (fun p hp => (hM _ horig x p hcx (hp.trans hcy)).symm)).1.mp h
            exact (ColoredOrder.entangled_orientation hba
              (fun p hp => hM _ horig p b (hp.trans hcx) (hbb.color_eq.symm.trans hcy))).2.mp h1
    | b6 c ts =>
      simp only [translateClause, List.mem_map] at hcl
      rcases hcl with ⟨t, ht, rfl⟩
      refine Quotient.ind fun x hx => ?_
      have hcx : M.color x = c := (hcol_orig hx).trans (mem_allOfOrig.mp ht)
      by_cases hct : c ∈ ts ∧ (endpointPruning M).ordinary x
      · obtain ⟨y, hcy, hsep, hlt⟩ := ordinary_has_later x hct.2
        refine ⟨Quotient.mk (compSetoid M) y, mem_allOfTargets.mpr ?_,
          retained_same_color hcy hsep hlt⟩
        rw [horig_mk, ← hcy, hcx]
        exact hct.1
      · obtain ⟨y, hy, hcl_xy⟩ := (endpointPruning M).preserves_upper ordinary_has_later x
          (· ∈ ts) (fun a ha => hM _ horig a (ha.trans hcx))
        refine ⟨Quotient.mk (compSetoid M) y, mem_allOfTargets.mpr ?_, ?_, hcl_xy⟩
        · rw [horig_mk]; exact hy
        · rintro (⟨ho, hblk⟩ | rfl)
          · have hcy : c ∈ ts := by rw [← hcx, hblk.color_eq]; exact hy
            exact hct ⟨hcy, ho⟩
          · exact M.irrefl x ((endpointPruning M).closed_suborder hcl_xy)
    | b7 c ts =>
      simp only [translateClause, List.mem_map] at hcl
      rcases hcl with ⟨t, ht, rfl⟩
      refine Quotient.ind fun x hx => ?_
      have hcx : M.color x = c := (hcol_orig hx).trans (mem_allOfOrig.mp ht)
      by_cases hct : c ∈ ts ∧ (endpointPruning M).ordinary x
      · obtain ⟨y, hcy, hsep, hlt⟩ := ordinary_has_earlier x hct.2
        refine ⟨Quotient.mk (compSetoid M) y, mem_allOfTargets.mpr ?_,
          retained_same_color hcy.symm (fun h => hsep h.symm) hlt⟩
        rw [horig_mk, ← hcy, hcx]
        exact hct.1
      · obtain ⟨y, hy, hcl_yx⟩ := (endpointPruning M).preserves_lower ordinary_has_earlier x
          (· ∈ ts) (fun a ha => hM _ horig a (ha.trans hcx))
        refine ⟨Quotient.mk (compSetoid M) y, mem_allOfTargets.mpr ?_, ?_, hcl_yx⟩
        · rw [horig_mk]; exact hy
        · rintro (⟨ho, hblk⟩ | rfl)
          · have hcy : c ∈ ts := by rw [← hcx, ← hblk.color_eq]; exact hy
            exact hct ⟨hcy, ((endpointPruning M).invariant hblk).mp ho⟩
          · exact M.irrefl y ((endpointPruning M).closed_suborder hcl_yx)
    | b8 c ts =>
      simp only [translateClause, List.mem_filterMap] at hcl
      rcases hcl with ⟨t, ht, hopt⟩
      split at hopt
      · simp at hopt
      · rename_i hnm
        cases hopt
        refine Quotient.ind fun x hx => ?_
        have hpx : pointNewColor I M x = NewColor.ofFin t := by
          rw [← hcol_eq, NewColor.toFin_ofFin]; exact hx
        have hcx : M.color x = c := (hcol_orig hx).trans (mem_allOfOrig.mp ht)
        obtain ⟨y, hy, hinc⟩ := hM _ horig x hcx
        have hnc : ¬ CompRel M x y := by
          rintro (⟨hox, hblk⟩ | rfl)
          · have hcin : c ∈ ts := by rw [← hcx, hblk.color_eq]; exact hy
            have hmulti : (pointNewColor I M x).isMulti = true := by
              change ¬ IsFirst M x ∧ ¬ IsLast M x at hox
              have hdec : decide (∃ z, M.Block x z ∧ z ≠ x) = true :=
                decide_eq_true ⟨y, hblk, Ne.symm hinc.1⟩
              unfold pointNewColor
              simp [hox.1, hox.2, hdec, NewColor.isMulti]
            rw [hpx] at hmulti
            simp [hmulti, hcin] at hnm
          · exact hinc.1 rfl
        have hci := (endpointPruning M).closed_incomparable hinc
        refine ⟨Quotient.mk (compSetoid M) y, mem_allOfTargets.mpr ?_,
          fun h => hnc (quot_eq_iff.mp h), fun h => hci.2.1 h.2, fun h => hci.2.2 h.2⟩
        rw [horig_mk]; exact hy
    | b9 allowed =>
      simp only [translateClause, List.mem_cons, List.not_mem_nil, or_false] at hcl
      subst hcl
      refine Quotient.ind fun x => mem_allOfTargets.mpr ?_
      rw [horig_mk]
      exact hM _ horig x
    | b10 ts =>
      simp only [translateClause, List.mem_cons, List.not_mem_nil, or_false] at hcl
      subst hcl
      obtain ⟨x, hx⟩ := hM _ horig
      refine ⟨Quotient.mk (compSetoid M) x, mem_allOfTargets.mpr ?_⟩
      rw [horig_mk]
      exact hx

end Completeness

/-! ### Finite branch enumeration and the executable `Decision.Reduction` -/

def entMarkPairs (I : NormalForm.Input) : List (Mark I.colors × Mark I.colors) :=
  (allMarks I.colors).flatMap fun m₁ =>
    (allMarks I.colors).filterMap fun m₂ =>
      if m₁.1.val < m₂.1.val && entangled I m₁.1 m₂.1 then some (m₁, m₂) else none

def entOrdPairs (I : NormalForm.Input) : List (Fin I.colors × Mark I.colors) :=
  (List.finRange I.colors).flatMap fun c =>
    (allMarks I.colors).filterMap fun m =>
      if entangled I c m.1 then some (c, m) else none

def enumMarkDirs {k : Nat} : List (Mark k × Mark k) → List (Mark k → Mark k → Bool)
  | [] => [fun _ _ => false]
  | (m₁, m₂) :: rest =>
      (enumMarkDirs rest).flatMap fun f =>
        [fun a b => if a = m₁ ∧ b = m₂ then false else f a b,
         fun a b => if a = m₁ ∧ b = m₂ then true else f a b]

def enumCutPos {k : Nat} : List (Fin k × Mark k) → List (Fin k → Mark k → Fin (2 * k + 2))
  | [] => [fun _ _ => ⟨0, by omega⟩]
  | (c, m) :: rest =>
      (enumCutPos rest).flatMap fun f =>
        (List.finRange (2 * k + 2)).map fun v =>
          fun c' m' => if c' = c ∧ m' = m then v else f c' m'

def allSpecs (I : NormalForm.Input) : List (BranchSpec I.colors) :=
  (enumMarkDirs (entMarkPairs I)).flatMap fun md =>
    (enumCutPos (entOrdPairs I)).map fun cp => ⟨md, cp⟩

def compressBranches (I : NormalForm.Input) : List Decision.ProtectedInput :=
  (allSpecs I).map (buildProtected I)

private def markIndex : List (Mark k × Mark k) → FiniteIndex (Mark k → Mark k → Bool)
  | [] => .ofList [fun _ _ => false]
  | (a, b) :: rest => ((markIndex rest).prod (.ofList [false, true])).map
      fun (tail, entry) x y => if x = a ∧ y = b then entry else tail x y

private theorem markIndex_covers (xs : List (Mark k × Mark k)) (f : Mark k → Mark k → Bool) :
    (markIndex xs).Covers f ↔ f ∈ enumMarkDirs xs := by
  induction xs generalizing f with
  | nil => simp [markIndex, enumMarkDirs, FiniteIndex.ofList_covers]
  | cons key xs ih =>
    rcases key with ⟨a, b⟩
    simp only [markIndex, enumMarkDirs, FiniteIndex.map_covers, FiniteIndex.prod_covers_components,
      FiniteIndex.ofList_covers, ih, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨⟨tail, entry⟩, ⟨ht, _⟩, eq⟩
      cases entry
      · exact ⟨tail, ht, .inl eq.symm⟩
      · exact ⟨tail, ht, .inr eq.symm⟩
    · rintro ⟨tail, ht, eq | eq⟩
      · exact ⟨(tail, false), ⟨ht, .inl rfl⟩, eq.symm⟩
      · exact ⟨(tail, true), ⟨ht, .inr rfl⟩, eq.symm⟩

private def cutIndex : List (Fin k × Mark k) → FiniteIndex (Fin k → Mark k → Fin (2 * k + 2))
  | [] => .ofList [fun _ _ => ⟨0, by omega⟩]
  | (a, b) :: rest => ((cutIndex rest).prod (.ofList (List.finRange (2 * k + 2)))).map
      fun (tail, entry) x y => if x = a ∧ y = b then entry else tail x y

private theorem cutIndex_covers (xs : List (Fin k × Mark k)) (f : Fin k → Mark k → Fin (2 * k + 2)) :
    (cutIndex xs).Covers f ↔ f ∈ enumCutPos xs := by
  induction xs generalizing f with
  | nil => simp [cutIndex, enumCutPos, FiniteIndex.ofList_covers]
  | cons key xs ih =>
    rcases key with ⟨a, b⟩
    simp only [cutIndex, enumCutPos, FiniteIndex.map_covers, FiniteIndex.prod_covers_components,
      FiniteIndex.ofList_covers, ih, List.mem_flatMap, List.mem_map]
    exact ⟨fun ⟨⟨tail, entry⟩, ⟨ht, he⟩, eq⟩ => ⟨tail, ht, entry, he, eq⟩,
      fun ⟨tail, ht, entry, he, eq⟩ => ⟨(tail, entry), ⟨ht, he⟩, eq⟩⟩

/-- Direct access to a block-compression choice. -/
def compressionIndex (I : NormalForm.Input) : FiniteIndex (BranchSpec I.colors) :=
  ((markIndex (entMarkPairs I)).prod (cutIndex (entOrdPairs I))).map
    fun (md, cp) => ⟨md, cp⟩

theorem compressionIndex_covers (I : NormalForm.Input) (s : BranchSpec I.colors) :
    (compressionIndex I).Covers s ↔ s ∈ allSpecs I := by
  simp only [compressionIndex, allSpecs, FiniteIndex.map_covers, FiniteIndex.prod_covers_components,
    markIndex_covers, cutIndex_covers, List.mem_flatMap, List.mem_map]
  exact ⟨fun ⟨⟨md, cp⟩, ⟨hm, hc⟩, eq⟩ => ⟨md, hm, cp, hc, eq⟩,
    fun ⟨md, hm, cp, hc, eq⟩ => ⟨(md, cp), ⟨hm, hc⟩, eq⟩⟩

theorem compressionIndex_count (I : NormalForm.Input) :
    (compressionIndex I).count = (compressBranches I).length := by
  have foldLength {α : Type} (xs : List α) (v : Nat) : (xs.map fun _ => v).sum = xs.length * v := by
    induction xs with
    | nil => simp
    | cons _ xs ih => simp [ih, Nat.add_mul, Nat.add_comm]
  have markCount (xs : List (Mark I.colors × Mark I.colors)) :
      (markIndex xs).count = (enumMarkDirs xs).length := by
    induction xs with
    | nil => rfl
    | cons key xs ih =>
      rcases key with ⟨a, b⟩
      simp [markIndex, enumMarkDirs, FiniteIndex.map, FiniteIndex.prod, FiniteIndex.ofList,
        ih, List.length_flatMap, foldLength]
  have cutCount (xs : List (Fin I.colors × Mark I.colors)) :
      (cutIndex xs).count = (enumCutPos xs).length := by
    induction xs with
    | nil => rfl
    | cons key xs ih =>
      rcases key with ⟨a, b⟩
      simp [cutIndex, enumCutPos, FiniteIndex.map, FiniteIndex.prod, FiniteIndex.ofList,
        ih, List.length_flatMap, foldLength]
  simp [compressionIndex, compressBranches, allSpecs, markCount, cutCount, FiniteIndex.map,
    FiniteIndex.prod, List.length_flatMap, foldLength]

private theorem enumMarkDirs_covers {k : Nat} (ps : List (Mark k × Mark k))
    (g : Mark k → Mark k → Bool) :
    ∃ f ∈ enumMarkDirs ps, ∀ p ∈ ps, f p.1 p.2 = g p.1 p.2 := by
  induction ps with
  | nil => exact ⟨fun _ _ => false, by simp [enumMarkDirs], by simp⟩
  | cons p rest ih =>
    rcases p with ⟨m₁, m₂⟩
    obtain ⟨f, hf, hagree⟩ := ih
    cases hval : g m₁ m₂
    · refine ⟨fun a b => if a = m₁ ∧ b = m₂ then false else f a b, ?_, ?_⟩
      · simp only [enumMarkDirs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨f, hf, Or.inl rfl⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · simp [hval]
        · by_cases heq : q.1 = m₁ ∧ q.2 = m₂
          · rcases heq with ⟨h1, h2⟩; rw [h1, h2, hval]; simp
          · simp [heq, hagree q hq']
    · refine ⟨fun a b => if a = m₁ ∧ b = m₂ then true else f a b, ?_, ?_⟩
      · simp only [enumMarkDirs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨f, hf, Or.inr rfl⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · simp [hval]
        · by_cases heq : q.1 = m₁ ∧ q.2 = m₂
          · rcases heq with ⟨h1, h2⟩; rw [h1, h2, hval]; simp
          · simp [heq, hagree q hq']

private theorem enumCutPos_covers {k : Nat} (ps : List (Fin k × Mark k))
    (g : Fin k → Mark k → Fin (2 * k + 2)) :
    ∃ f ∈ enumCutPos ps, ∀ p ∈ ps, f p.1 p.2 = g p.1 p.2 := by
  induction ps with
  | nil => exact ⟨fun _ _ => ⟨0, by omega⟩, by simp [enumCutPos], by simp⟩
  | cons p rest ih =>
    rcases p with ⟨c, m⟩
    obtain ⟨f, hf, hagree⟩ := ih
    refine ⟨fun c' m' => if c' = c ∧ m' = m then g c m else f c' m', ?_, ?_⟩
    · simp only [enumCutPos, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      exact ⟨f, hf, g c m, rfl⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · simp
      · by_cases heq : q.1 = c ∧ q.2 = m
        · rcases heq with ⟨h1, h2⟩; simp [h1, h2]
        · simp [heq, hagree q hq']

private theorem flatMap_congr {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem buildInput_congr (I : NormalForm.Input) {s₁ s₂ : BranchSpec I.colors}
    (hmd : ∀ p ∈ entMarkPairs I, s₁.markDir p.1 p.2 = s₂.markDir p.1 p.2)
    (hcp : ∀ p ∈ entOrdPairs I, s₁.cutPos p.1 p.2 = s₂.cutPos p.1 p.2) :
    buildInput I s₁ = buildInput I s₂ := by
  unfold buildInput
  congr 1
  congr 1
  apply flatMap_congr
  intro cl hcl
  cases cl with
  | b1 _ | b2a _ | b2b _ _ | b3 _ _ | b4 _ _ | b5a _ | b6 _ _ | b7 _ _ | b8 _ _ | b9 _ | b10 _ =>
    rfl
  | b5b c₁ c₂ =>
    dsimp only [translateClause]
    split
    · rfl
    · rename_i hne
      have he12 : entangled I c₁ c₂ = true := decide_eq_true ⟨hne, Or.inl hcl⟩
      have he21 : entangled I c₂ c₁ = true := decide_eq_true ⟨Ne.symm hne, Or.inr hcl⟩
      have h1 : ∀ m₁ ∈ [(c₁, false), (c₁, true)], ∀ m₂ ∈ [(c₂, false), (c₂, true)],
          orientedMarkDir s₁ m₁ m₂ = orientedMarkDir s₂ m₁ m₂ := by
        intro m₁ hm₁ m₂ hm₂
        have hm₁' : m₁.1 = c₁ := by simp at hm₁; rcases hm₁ with rfl | rfl <;> rfl
        have hm₂' : m₂.1 = c₂ := by simp at hm₂; rcases hm₂ with rfl | rfl <;> rfl
        unfold orientedMarkDir
        by_cases hlt : m₁.1.val < m₂.1.val
        · simp only [hlt, ite_true]
          apply hmd (m₁, m₂)
          simp only [entMarkPairs, List.mem_flatMap, List.mem_filterMap]
          refine ⟨m₁, mem_allMarks m₁, m₂, mem_allMarks m₂, ?_⟩
          rw [hm₁', hm₂'] at hlt
          simp [hm₁', hm₂', hlt, he12]
        · simp only [hlt, ite_false]
          have hgt : m₂.1.val < m₁.1.val := by
            have : m₁.1.val ≠ m₂.1.val := fun h => hne (hm₁'.symm.trans ((Fin.ext h).trans hm₂'))
            omega
          congr 1
          apply hmd (m₂, m₁)
          simp only [entMarkPairs, List.mem_flatMap, List.mem_filterMap]
          refine ⟨m₂, mem_allMarks m₂, m₁, mem_allMarks m₁, ?_⟩
          rw [hm₁', hm₂'] at hgt
          simp [hm₁', hm₂', hgt, he21]
      have h2 : ∀ m₂ ∈ [(c₂, false), (c₂, true)], s₁.cutPos c₁ m₂ = s₂.cutPos c₁ m₂ := by
        intro m₂ hm₂
        have hm₂' : m₂.1 = c₂ := by simp at hm₂; rcases hm₂ with rfl | rfl <;> rfl
        apply hcp (c₁, m₂)
        simp only [entOrdPairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
        exact ⟨c₁, m₂, mem_allMarks m₂, by simp [hm₂', he12]⟩
      have h3 : ∀ m₁ ∈ [(c₁, false), (c₁, true)], s₁.cutPos c₂ m₁ = s₂.cutPos c₂ m₁ := by
        intro m₁ hm₁
        have hm₁' : m₁.1 = c₁ := by simp at hm₁; rcases hm₁ with rfl | rfl <;> rfl
        apply hcp (c₂, m₁)
        simp only [entOrdPairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
        exact ⟨c₂, m₁, mem_allMarks m₁, by simp [hm₁', he21]⟩
      congr 1
      · congr 1
        · congr 1
          · apply flatMap_congr; intro m₁ hm₁
            apply List.map_congr_left; intro m₂ hm₂
            rw [h1 m₁ hm₁ m₂ hm₂]
          · apply flatMap_congr; intro j _
            apply flatMap_congr; intro m₂ hm₂
            rw [h2 m₂ hm₂]
        · apply flatMap_congr; intro m₁ hm₁
          apply flatMap_congr; intro j _
          rw [h3 m₁ hm₁]

/-- Executable finite disjunctive reduction from general B1–B10 normal forms
to protected-entanglement normal forms. -/
def reduction : Decision.Reduction Decision.NormalSat Decision.ProtectedSat where
  branches := compressBranches
  correct I := by
    constructor
    · rintro ⟨M, hM⟩
      let s := extractSpec I M
      obtain ⟨md, hmd_mem, hmd_eq⟩ := enumMarkDirs_covers (entMarkPairs I) s.markDir
      obtain ⟨cp, hcp_mem, hcp_eq⟩ := enumCutPos_covers (entOrdPairs I) s.cutPos
      let s' : BranchSpec I.colors := ⟨md, cp⟩
      refine ⟨buildProtected I s', ?_, ?_⟩
      · simp only [compressBranches, allSpecs, List.mem_map, List.mem_flatMap]
        exact ⟨s', ⟨md, hmd_mem, cp, hcp_mem, rfl⟩, rfl⟩
      · have heq : buildInput I s' = buildInput I s :=
          buildInput_congr I (fun p hp => hmd_eq p hp) (fun p hp => hcp_eq p hp)
        change NormalForm.Satisfiable.{0} (buildInput I s')
        rw [heq]
        exact ⟨compressModel hM, compressModel_models hM⟩
    · rintro ⟨b, hb, hsat⟩
      simp only [compressBranches, List.mem_map] at hb
      rcases hb with ⟨s, _, rfl⟩
      exact soundness I s hsat

/-! ### Polynomial branch size and single-exponential branch count bounds -/

theorem newColors_bound (k : Nat) : newColors k = 4 * k * k + 4 * k := by
  unfold newColors
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
  have h2 : 2 * (k * (2 * k)) = 4 * k * k := by
    calc 2 * (k * (2 * k)) = (2 * 2) * k * k := by ac_rfl
      _ = 4 * k * k := rfl
  omega

private theorem sum_map_const {α : Type} (xs : List α) (n : Nat) :
    (xs.map fun _ => n).sum = xs.length * n := by
  induction xs with
  | nil => simp
  | cons _ xs ih => simp [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem enumMarkDirs_length {k : Nat} (ps : List (Mark k × Mark k)) :
    (enumMarkDirs ps).length = 2 ^ ps.length := by
  induction ps with
  | nil => simp [enumMarkDirs]
  | cons p rest ih =>
    rcases p with ⟨m₁, m₂⟩
    simp only [enumMarkDirs, List.length_flatMap, List.length_cons, List.length_nil]
    rw [sum_map_const, ih, Nat.pow_succ]

theorem enumCutPos_length {k : Nat} (ps : List (Fin k × Mark k)) :
    (enumCutPos ps).length = (2 * k + 2) ^ ps.length := by
  induction ps with
  | nil => simp [enumCutPos]
  | cons p rest ih =>
    rcases p with ⟨c, m⟩
    simp only [enumCutPos, List.length_flatMap, List.length_map, List.length_finRange,
      List.length_cons]
    rw [sum_map_const, ih, Nat.pow_succ]

private theorem sum_map_le {α : Type} (xs : List α) (f : α → Nat) (k : Nat)
    (h : ∀ x ∈ xs, f x ≤ k) : (xs.map f).sum ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem entMarkPairs_length_le (I : NormalForm.Input) :
    (entMarkPairs I).length ≤ 4 * I.colors * I.colors := by
  unfold entMarkPairs
  rw [List.length_flatMap]
  have h2 := sum_map_le (allMarks I.colors)
    (fun m₁ : Mark I.colors => ((allMarks I.colors).filterMap fun m₂ =>
      if m₁.1.val < m₂.1.val && entangled I m₁.1 m₂.1 then some (m₁, m₂) else none).length)
    (2 * I.colors)
    (fun m₁ _ => Nat.le_trans (List.length_filterMap_le ..) (by rw [length_allMarks]; exact Nat.le_refl _))
  have h3 : (allMarks I.colors).length * (2 * I.colors) = 4 * I.colors * I.colors := by
    rw [length_allMarks]
    calc 2 * I.colors * (2 * I.colors) = (2 * 2) * I.colors * I.colors := by ac_rfl
      _ = 4 * I.colors * I.colors := rfl
  exact Nat.le_trans h2 (Nat.le_of_eq h3)

theorem entOrdPairs_length_le (I : NormalForm.Input) :
    (entOrdPairs I).length ≤ 2 * I.colors * I.colors := by
  unfold entOrdPairs
  rw [List.length_flatMap]
  have h2 := sum_map_le (List.finRange I.colors)
    (fun c : Fin I.colors => ((allMarks I.colors).filterMap fun m =>
      if entangled I c m.1 then some (c, m) else none).length)
    (2 * I.colors)
    (fun c _ => Nat.le_trans (List.length_filterMap_le ..) (by rw [length_allMarks]; exact Nat.le_refl _))
  have h3 : (List.finRange I.colors).length * (2 * I.colors) = 2 * I.colors * I.colors := by
    rw [List.length_finRange]; ac_rfl
  exact Nat.le_trans h2 (Nat.le_of_eq h3)

theorem compressBranches_length_le (I : NormalForm.Input) :
    (compressBranches I).length ≤
      2 ^ (4 * I.colors * I.colors) * (2 * I.colors + 2) ^ (2 * I.colors * I.colors) := by
  simp only [compressBranches, allSpecs, List.length_map, List.length_flatMap]
  rw [sum_map_const, enumMarkDirs_length, enumCutPos_length]
  exact Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (entMarkPairs_length_le I))
    (Nat.pow_le_pow_right (by omega) (entOrdPairs_length_le I))

end FO2PO.BlockCompression

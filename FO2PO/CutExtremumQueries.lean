import FO2PO.ProtectedCutQueries

/-! Check an exact union or intersection of coded cuts over a finite label
class, using three whole-tree queries. -/

namespace FO2PO.CutExtremumQueries

open ProtectedCutQueries TreeQueryCompiler TreeQueries TreeRegisters ModelPrep OrbitPairs

/-- At a chain node, look for a source in the specified class whose cut
includes the node (for a union) or excludes it (for an intersection).
Separate the open and closed candidates so that each request has a fixed
strictness. -/
def witnessQuery (C : CutCode s r) (sources : Fin s → Bool)
    (upper closed : Bool) (storage : Query s r) : Query s r :=
  { storage with
    scope := .whole
    lower := !upper
    weak := fun _ => closed == upper
    value := C.boundary
    threshold := C.rank
    mask := fun p => sources p && (C.closed p == closed) }

def violationQuery (C : CutCode s r) (upper : Bool) (storage : Query s r) : Query s r :=
  if upper then excess C storage else deficit C storage

private theorem absent_iff (closed : Bool) (v p : Node) :
    (¬ (treeLt v p ∨ (closed = true ∧ v = p))) ↔
      treeLt p v ∨ (closed = false ∧ v = p) := by
  constructor
  · intro hn
    rcases treeLt_total v p with he | hl | hg
    · right
      refine ⟨?_, he⟩
      cases hc : closed
      · rfl
      · exact False.elim (hn (Or.inr ⟨hc, he⟩))
    · exact False.elim (hn (Or.inl hl))
    · exact Or.inl hg
  · intro h hpos
    rcases h with hlt | ⟨ho, he⟩
    · rcases hpos with h' | ⟨_, he⟩
      · exact treeLt_irrefl _ (treeLt_trans hlt h')
      · rw [he] at hlt
        exact treeLt_irrefl _ hlt
    · rcases hpos with h' | ⟨hc, _⟩
      · rw [he] at h'
        exact treeLt_irrefl _ h'
      · simp [ho] at hc

private theorem witness_comparison (upper closed : Bool) (v p : Node) :
    (if closed = upper then (orientedOrder (!upper) treeAxisOrder).le v p
      else (orientedOrder (!upper) treeAxisOrder).lt v p) ↔
      (if upper then treeLt v p ∨ (closed = true ∧ v = p)
        else ¬ (treeLt v p ∨ (closed = true ∧ v = p))) := by
  cases upper
  · cases closed
    · simpa [orientedOrder, AxisOrder.le, treeAxisOrder, or_comm] using
        (absent_iff false v p).symm
    · simpa [orientedOrder, treeAxisOrder, and_comm] using (absent_iff true v p).symm
  · cases closed <;> simp [orientedOrder, AxisOrder.le, treeAxisOrder, or_comm]

theorem witness_answer_iff {qs : Fin k → Query s r} {q : Node → Fin s} {V : Node → Fin r → Node}
    (C : CutCode s r) (sources : Fin s → Bool) (upper closed : Bool) (storage : Query s r)
    (i : Fin k) (hi : qs i = witnessQuery C sources upper closed storage)
    (h : LocalRun (qs i) q V) (hb : Breaks (qs i) q) (ex : TreeExtrema.Exact (layout qs) V)
    (t : Node) (ht : C.chain (q t) = true) :
    (qs i).answer (q t) = true ↔ ∃ x, sources (q x) = true ∧ C.closed (q x) = closed ∧
      (if upper then cut C q V x t else ¬ cut C q V x t) := by
  rw [query_answer_iff i h hb ex t, hi]
  simp only [witnessQuery, Scope.contains, Bool.and_eq_true, beq_iff_eq, true_and]
  apply exists_congr
  intro x
  rw [← and_assoc]
  apply and_congr_right
  rintro ⟨_, hc⟩
  simpa only [cut, ht, true_and, hc] using
    witness_comparison upper closed (V t C.rank) (V x C.boundary)

private theorem union_witnesses {A B : Bool} {P T : Node → Prop} {flag : Node → Bool}
    (ha : A = true ↔ ∃ x, P x ∧ flag x = false ∧ T x)
    (hb : B = true ↔ ∃ x, P x ∧ flag x = true ∧ T x) :
    (A || B) = true ↔ ∃ x, P x ∧ T x := by
  rw [Bool.or_eq_true, ha, hb]
  constructor
  · rintro (⟨x, hp, _, hx⟩ | ⟨x, hp, _, hx⟩) <;> exact ⟨x, hp, hx⟩
  · rintro ⟨x, hp, hx⟩
    cases h : flag x
    · exact Or.inl ⟨x, hp, h, hx⟩
    · exact Or.inr ⟨x, hp, h, hx⟩
theorem witnesses_iff {qs : Fin k → Query s r} {q : Node → Fin s} {V : Node → Fin r → Node}
    (C : CutCode s r) (sources : Fin s → Bool) (upper : Bool) (storeOpen storeClosed : Query s r)
    {o c : Fin k} (ho : qs o = witnessQuery C sources upper false storeOpen)
    (hc : qs c = witnessQuery C sources upper true storeClosed)
    (h : ∀ i, LocalRun (qs i) q V ∧ Breaks (qs i) q) (ex : TreeExtrema.Exact (layout qs) V)
    (t : Node) (ht : C.chain (q t) = true) :
    ((qs o).answer (q t) || (qs c).answer (q t)) = true ↔
      ∃ x, sources (q x) = true ∧ (if upper then cut C q V x t else ¬ cut C q V x t) := by
  exact union_witnesses
    (witness_answer_iff C sources upper false storeOpen o ho (h o).1 (h o).2 ex t ht)
    (witness_answer_iff C sources upper true storeClosed c hc (h c).1 (h c).2 ex t ht)

/-- The empty union is empty and the empty intersection is the whole chain. -/
def familyCut (C : CutCode s r) (sources : Fin s → Bool) (upper : Bool)
    (q : Node → Fin s) (V : Node → Fin r → Node) (t : Node) : Prop :=
  C.chain (q t) = true ∧
    (if upper then ∃ x, sources (q x) = true ∧ cut C q V x t
      else ∀ x, sources (q x) = true → cut C q V x t)

/-- The two node-local parts of the extremum check. The first is installed
at source nodes and the second at the appropriate part of the chain. -/
def checks (C : CutCode s r) (sources : Fin s → Bool) (upper : Bool)
    (bad openWitness closedWitness : Query s r) (p : Fin s) : Bool :=
  (!sources p || !bad.answer p) &&
    (!(C.chain p && (C.named p == upper)) || openWitness.answer p || closedWitness.answer p)

private theorem violation_answer_iff {qs : Fin k → Query s r} {q : Node → Fin s} {V : Node → Fin r → Node}
    (C : CutCode s r) (upper : Bool) (storage : Query s r)
    (i : Fin k) (hi : qs i = violationQuery C upper storage)
    (h : LocalRun (qs i) q V) (hb : Breaks (qs i) q) (ex : TreeExtrema.Exact (layout qs) V)
    (x : Node) :
    (qs i).answer (q x) = true ↔
      ∃ t, if upper then cut C q V x t ∧ ¬ namedCut C q t
        else namedCut C q t ∧ ¬ cut C q V x t := by
  cases upper
  · exact deficit_answer_iff C storage i hi h hb ex x
  · exact excess_answer_iff C storage i hi h hb ex x

theorem checks_iff_familyCut
    {qs : Fin k → Query s r} {q : Node → Fin s} {V : Node → Fin r → Node}
    (C : CutCode s r) (sources : Fin s → Bool) (upper : Bool)
    (storeBad storeOpen storeClosed : Query s r) {b o c : Fin k}
    (hb : qs b = violationQuery C upper storeBad)
    (ho : qs o = witnessQuery C sources upper false storeOpen)
    (hc : qs c = witnessQuery C sources upper true storeClosed)
    (h : ∀ i, LocalRun (qs i) q V ∧ Breaks (qs i) q)
    (ex : TreeExtrema.Exact (layout qs) V) :
    (∀ u, checks C sources upper (qs b) (qs o) (qs c) (q u) = true) ↔
      namedCut C q = familyCut C sources upper q V := by
  classical
  have hbad (x : Node) := violation_answer_iff C upper storeBad b hb (h b).1 (h b).2 ex x
  have hwit (t : Node) (ht : C.chain (q t) = true) :=
    witnesses_iff C sources upper storeOpen storeClosed ho hc h ex t ht
  have hchecks (u : Node) :
      checks C sources upper (qs b) (qs o) (qs c) (q u) = true ↔
        (sources (q u) = true → (qs b).answer (q u) = false) ∧
        (C.chain (q u) = true → C.named (q u) = upper →
          ((qs o).answer (q u) || (qs c).answer (q u)) = true) := by
    unfold checks
    cases sources (q u) <;> cases (qs b).answer (q u) <;> cases C.chain (q u) <;>
      cases C.named (q u) <;> cases upper <;> simp
  constructor
  · intro hall
    funext t
    apply propext
    by_cases ht : C.chain (q t) = true
    · cases upper
      · constructor
        · intro hnt
          refine ⟨ht, ?_⟩
          intro x hx
          apply Classical.byContradiction
          intro hn
          have hyes := (hbad x).mpr ⟨t, hnt, hn⟩
          rw [((hchecks x).mp (hall x)).1 hx] at hyes
          contradiction
        · rintro ⟨_, htall⟩
          refine ⟨ht, ?_⟩
          cases hnt : C.named (q t)
          · obtain ⟨x, hx, hn⟩ := (hwit t ht).mp (((hchecks t).mp (hall t)).2 ht hnt)
            exact (hn (htall x hx)).elim
          · rfl
      · constructor
        · intro hnt
          exact ⟨ht, (hwit t ht).mp (((hchecks t).mp (hall t)).2 ht hnt.2)⟩
        · rintro ⟨_, x, hx, hxt⟩
          apply Classical.byContradiction
          intro hn
          have hyes := (hbad x).mpr ⟨t, hxt, hn⟩
          rw [((hchecks x).mp (hall x)).1 hx] at hyes
          contradiction
    · simp [namedCut, familyCut, ht]
  · intro he u
    apply (hchecks u).mpr
    refine ⟨?_, ?_⟩
    · intro hs
      cases hv : (qs b).answer (q u)
      · rfl
      · obtain ⟨t, hv'⟩ := (hbad u).mp hv
        cases upper
        · obtain ⟨hnt, hn⟩ := hv'
          have ht := (congrFun he t).mp hnt
          exact (hn (ht.2 u hs)).elim
        · obtain ⟨hct, hn⟩ := hv'
          exact (hn ((congrFun he t).mpr ⟨hct.1, u, hs, hct⟩)).elim
    · intro ht hn
      apply (hwit u ht).mpr
      cases upper
      · apply Classical.byContradiction
        intro hnone
        have hall : familyCut C sources false q V u := ⟨ht, fun x hx => by
          apply Classical.byContradiction
          intro hnot
          exact hnone ⟨x, hx, hnot⟩⟩
        have hnt : namedCut C q u := (congrFun he u).mpr hall
        simp [namedCut, hn] at hnt
      · exact ((congrFun he u).mp ⟨ht, hn⟩).2

/-- Test whether a source from the specified class realizes the named cut. -/
def attainmentQuery (sources : Fin s → Bool) (outward inward storage : Query s r) : Query s r :=
  existence .whole (fun p => sources p && sameCut outward inward p) storage

theorem attainment_answer_iff {qs : Fin k → Query s r} {q : Node → Fin s} {V : Node → Fin r → Node}
    (C : CutCode s r) (sources : Fin s → Bool)
    (storeOut storeIn storeHit : Query s r) {e d a : Fin k}
    (he : qs e = excess C storeOut) (hd : qs d = deficit C storeIn)
    (ha : qs a = attainmentQuery sources (qs e) (qs d) storeHit)
    (h : ∀ i, LocalRun (qs i) q V ∧ Breaks (qs i) q)
    (ex : TreeExtrema.Exact (layout qs) V) (u : Node) :
    (qs a).answer (q u) = true ↔
      ∃ x, sources (q x) = true ∧ (cut C q V x = namedCut C q) := by
  rw [existence_answer_iff .whole _ storeHit a ha (h a).1 (h a).2 ex u]
  simp only [Scope.contains, and_true, Bool.and_eq_true]
  exact exists_congr (fun x => and_congr Iff.rfl (sameCut_iff C storeOut storeIn he hd h ex x))

end FO2PO.CutExtremumQueries

import FO2PO.Syntax

namespace FO2PO.Scott

universe u

def swapVar : Var → Var
  | .x => .y
  | .y => .x

@[simp] theorem swapVar_swapVar (v : Var) : swapVar (swapVar v) = v := by
  cases v <;> rfl

def assignPair {D : Type u} (a b : D) : Assignment D
  | .x => a
  | .y => b

@[simp] theorem assignPair_x {D : Type u} (a b : D) : assignPair a b .x = a := rfl
@[simp] theorem assignPair_y {D : Type u} (a b : D) : assignPair a b .y = b := rfl

theorem assignPair_eq {D : Type u} (e : Assignment D) : assignPair (e .x) (e .y) = e := by
  funext v; cases v <;> rfl

theorem update_x_eq_assignPair {D : Type u} (e : Assignment D) (d : D) :
    update e .x d = assignPair d (e .y) := by
  funext v; cases v <;> rfl

theorem update_y_eq_assignPair {D : Type u} (e : Assignment D) (d : D) :
    update e .y d = assignPair (e .x) d := by
  funext v; cases v <;> rfl

/-- Quantifier-free two-variable formulas over a finite relational signature. -/
inductive QFFormula (σ : Signature) where
  | falsum
  | eq (u v : Var)
  | lt (u v : Var)
  | rel (r : Fin σ.length) (args : Fin (σ.get r) → Var)
  | neg (p : QFFormula σ)
  | and (p q : QFFormula σ)

namespace QFFormula

def or (p q : QFFormula σ) : QFFormula σ := neg (and (neg p) (neg q))
def imp (p q : QFFormula σ) : QFFormula σ := or (neg p) q
def verum : QFFormula σ := neg falsum

def nodes : QFFormula σ → Nat
  | .falsum | .eq .. | .lt .. | .rel .. => 1
  | .neg p => 1 + p.nodes
  | .and p q => 1 + p.nodes + q.nodes

def swapVar : QFFormula σ → QFFormula σ
  | .falsum => .falsum
  | .eq u v => .eq (Scott.swapVar u) (Scott.swapVar v)
  | .lt u v => .lt (Scott.swapVar u) (Scott.swapVar v)
  | .rel r args => .rel r (fun i => Scott.swapVar (args i))
  | .neg p => .neg p.swapVar
  | .and p q => .and p.swapVar q.swapVar

def toFormula : QFFormula σ → Formula σ
  | .falsum => .falsum
  | .eq u v => .eq u v
  | .lt u v => .lt u v
  | .rel r args => .rel r args
  | .neg p => .neg p.toFormula
  | .and p q => .and p.toFormula q.toFormula

def Holds (M : Model.{u} σ) (e : Assignment M.Domain) : QFFormula σ → Prop
  | .falsum => False
  | .eq a b => e a = e b
  | .lt a b => M.lt (e a) (e b)
  | .rel r args => M.rel r (fun i => e (args i))
  | .neg p => ¬ Holds M e p
  | .and p q => Holds M e p ∧ Holds M e q

@[simp] theorem holds_toFormula (M : Model.{u} σ) (e : Assignment M.Domain) (p : QFFormula σ) :
    FO2PO.Holds M e p.toFormula ↔ Holds M e p := by
  induction p with
  | falsum | eq | lt | rel => rfl
  | neg p ih => exact not_congr ih
  | and p q ip iq => exact and_congr ip iq

theorem holds_verum (M : Model.{u} σ) (e : Assignment M.Domain) : Holds M e verum :=
  fun h => h

theorem holds_imp (M : Model.{u} σ) (e : Assignment M.Domain) (p q : QFFormula σ) :
    Holds M e (p.imp q) ↔ (Holds M e p → Holds M e q) := by
  classical
  simp only [imp, or, Holds]
  by_cases hp : Holds M e p <;> by_cases hq : Holds M e q <;> simp [hp, hq]

theorem holds_swapVar (M : Model.{u} σ) (e : Assignment M.Domain) (p : QFFormula σ) :
    Holds M e p.swapVar ↔ Holds M (fun v => e (Scott.swapVar v)) p := by
  induction p with
  | falsum | eq | lt | rel => rfl
  | neg p ih => exact not_congr ih
  | and p q ip iq => exact and_congr ip iq

theorem holds_swapVar_pair (M : Model.{u} σ) (a b : M.Domain) (p : QFFormula σ) :
    Holds M (assignPair a b) p.swapVar ↔ Holds M (assignPair b a) p := by
  rw [holds_swapVar]
  have h : (fun v : Var => assignPair a b (Scott.swapVar v)) = assignPair b a := by
    funext v; cases v <;> rfl
  rw [h]

theorem swapVar_nodes (p : QFFormula σ) : p.swapVar.nodes = p.nodes := by
  induction p with
  | falsum | eq | lt | rel => rfl
  | neg p ih => simp [swapVar, nodes, ih]
  | and p q ip iq => simp [swapVar, nodes, ip, iq]

def conjoinAll : List (QFFormula σ) → QFFormula σ
  | [] => verum
  | p :: ps => .and p (conjoinAll ps)

theorem holds_conjoinAll (M : Model.{u} σ) (e : Assignment M.Domain) (ps : List (QFFormula σ)) :
    Holds M e (conjoinAll ps) ↔ ∀ p ∈ ps, Holds M e p := by
  induction ps with
  | nil => simp [conjoinAll, holds_verum]
  | cons p ps ih =>
    simp only [conjoinAll, Holds, ih, List.mem_cons, forall_eq_or_imp]

end QFFormula

/-- Scott normal form: one universal quantifier-free 2-point matrix and a finite
list of `∀x ∃y` quantifier-free obligations. -/
structure ScottForm where
  sig : Signature
  univ : QFFormula sig
  obligations : List (QFFormula sig)

def ScottModels (S : ScottForm) (M : Model.{u} S.sig) : Prop :=
  (∀ a b : M.Domain, QFFormula.Holds M (assignPair a b) S.univ) ∧
  (∀ β ∈ S.obligations, ∀ a : M.Domain, ∃ b : M.Domain, QFFormula.Holds M (assignPair a b) β)

def ScottSat (S : ScottForm) : Prop :=
  ∃ M : Model.{u} S.sig, ScottModels S M

/-! ### Pre-allocated extended signature for fresh unary predicates -/

def countEx {σ : Signature} : Formula σ → Nat
  | .falsum | .eq .. | .lt .. | .rel .. => 0
  | .neg p => countEx p
  | .and p q => countEx p + countEx q
  | .ex _ p => 1 + countEx p

theorem countEx_le_nodes {σ : Signature} (p : Formula σ) : countEx p ≤ p.nodes := by
  induction p with
  | falsum | eq | lt | rel => simp [countEx, Formula.nodes]
  | neg p ih => simp [countEx, Formula.nodes]; omega
  | and p q ip iq => simp [countEx, Formula.nodes]; omega
  | ex _ p ih => simp [countEx, Formula.nodes]; omega

abbrev extSig (σ : Signature) (total : Nat) : Signature :=
  σ ++ List.replicate total 1

theorem extSig_length (σ : Signature) (total : Nat) :
    (extSig σ total).length = σ.length + total := by
  simp [extSig]

def origRel {σ : Signature} {total : Nat} (r : Fin σ.length) : Fin (extSig σ total).length :=
  ⟨r.val, by rw [extSig_length]; omega⟩

theorem origRel_arity {σ : Signature} {total : Nat} (r : Fin σ.length) :
    (extSig σ total).get (origRel (total := total) r) = σ.get r := by
  change (σ ++ List.replicate total 1)[r.val]'(by simp; omega) = σ[r.val]'r.isLt
  exact List.getElem_append_left r.isLt

def freshRel (σ : Signature) (total idx : Nat) (h : idx < total) : Fin (extSig σ total).length :=
  ⟨σ.length + idx, by rw [extSig_length]; omega⟩

theorem freshRel_arity (σ : Signature) (total idx : Nat) (h : idx < total) :
    (extSig σ total).get (freshRel σ total idx h) = 1 := by
  change (σ ++ List.replicate total 1)[σ.length + idx]'(by simp; omega) = 1
  rw [List.getElem_append_right (Nat.le_add_right ..)]
  have hsub : σ.length + idx - σ.length = idx := Nat.add_sub_cancel_left ..
  simp [hsub]

def freshAtom (σ : Signature) (total idx : Nat) (h : idx < total) (v : Var) :
    QFFormula (extSig σ total) :=
  .rel (freshRel σ total idx h) (fun _ => v)

def freshHolds {σ : Signature} {total : Nat} (M : Model.{u} (extSig σ total))
    (idx : Nat) (h : idx < total) (d : M.Domain) : Prop :=
  M.rel (freshRel σ total idx h) (fun _ => d)

@[simp] theorem holds_freshAtom {σ : Signature} {total : Nat}
    (M : Model.{u} (extSig σ total)) (e : Assignment M.Domain)
    (idx : Nat) (h : idx < total) (v : Var) :
    QFFormula.Holds M e (freshAtom σ total idx h v) ↔ freshHolds M idx h (e v) := Iff.rfl

/-! ### Bottom-up quantifier elimination into Scott normal form -/

structure ElimRes (σ : Signature) (total : Nat) where
  qf : QFFormula (extSig σ total)
  univs : List (QFFormula (extSig σ total))
  obls : List (QFFormula (extSig σ total))

def elim {σ : Signature} (total : Nat) :
    (p : Formula σ) → (next : Nat) → next + countEx p ≤ total → ElimRes σ total
  | .falsum, _, _ => ⟨.falsum, [], []⟩
  | .eq u v, _, _ => ⟨.eq u v, [], []⟩
  | .lt u v, _, _ => ⟨.lt u v, [], []⟩
  | .rel r args, _, _ =>
      ⟨.rel (origRel r) (fun i => args (i.cast (origRel_arity r))), [], []⟩
  | .neg p, next, h =>
      let res := elim total p next h
      ⟨.neg res.qf, res.univs, res.obls⟩
  | .and p q, next, h =>
      let r1 := elim total p next (by simp [countEx] at h; omega)
      let r2 := elim total q (next + countEx p) (by simp [countEx] at h; omega)
      ⟨.and r1.qf r2.qf, r1.univs ++ r2.univs, r1.obls ++ r2.obls⟩
  | .ex v p, next, h =>
      have hlt : next < total := by simp [countEx] at h; omega
      let res := elim total p (next + 1) (by simp [countEx] at h; omega)
      let atomX := freshAtom σ total next hlt .x
      let atomY := freshAtom σ total next hlt .y
      match v with
      | .y =>
        ⟨atomX, res.qf.imp atomX :: res.univs, atomX.imp res.qf :: res.obls⟩
      | .x =>
        let body := res.qf.swapVar
        ⟨atomY, body.imp atomX :: res.univs, atomX.imp body :: res.obls⟩

def scottify {σ : Signature} (φ : Formula.Sentence σ) : ScottForm :=
  let total := countEx φ.1
  let res := elim total φ.1 0 (by omega)
  { sig := extSig σ total
    univ := QFFormula.conjoinAll (res.qf :: res.univs)
    obligations := res.obls }

/-! ### Exact size bounds -/

theorem elim_counts {σ : Signature} (total : Nat) (p : Formula σ) (next : Nat)
    (h : next + countEx p ≤ total) :
    (elim total p next h).univs.length = countEx p ∧
    (elim total p next h).obls.length = countEx p := by
  induction p generalizing next with
  | falsum | eq | lt | rel => simp [elim, countEx]
  | neg p ih => exact ih next h
  | and p q ip iq =>
    obtain ⟨u1, o1⟩ := ip next (by simp [countEx] at h; omega)
    obtain ⟨u2, o2⟩ := iq (next + countEx p) (by simp [countEx] at h; omega)
    simp [elim, countEx, u1, u2, o1, o2]
  | ex v p ih =>
    obtain ⟨u, o⟩ := ih (next + 1) (by simp [countEx] at h; omega)
    cases v <;> simp [elim, countEx, u, o] <;> omega

theorem scottify_sig_length {σ : Signature} (φ : Formula.Sentence σ) :
    (scottify φ).sig.length = σ.length + countEx φ.1 :=
  extSig_length σ (countEx φ.1)

theorem scottify_sig_length_le {σ : Signature} (φ : Formula.Sentence σ) :
    (scottify φ).sig.length ≤ σ.length + φ.1.nodes := by
  rw [scottify_sig_length]
  exact Nat.add_le_add_left (countEx_le_nodes φ.1) _

theorem scottify_obligations_length {σ : Signature} (φ : Formula.Sentence σ) :
    (scottify φ).obligations.length = countEx φ.1 :=
  (elim_counts (countEx φ.1) φ.1 0 (by omega)).2

theorem scottify_obligations_le {σ : Signature} (φ : Formula.Sentence σ) :
    (scottify φ).obligations.length ≤ φ.1.nodes := by
  rw [scottify_obligations_length]
  exact countEx_le_nodes φ.1

theorem elim_qf_nodes_le {σ : Signature} (total : Nat) (p : Formula σ) (next : Nat)
    (h : next + countEx p ≤ total) :
    (elim total p next h).qf.nodes ≤ p.nodes := by
  induction p generalizing next with
  | falsum | eq | lt | rel => simp [elim, QFFormula.nodes, Formula.nodes]
  | neg p ih =>
    have := ih next h
    simp [elim, QFFormula.nodes, Formula.nodes]; omega
  | and p q ip iq =>
    have h1 := ip next (by simp [countEx] at h; omega)
    have h2 := iq (next + countEx p) (by simp [countEx] at h; omega)
    simp [elim, QFFormula.nodes, Formula.nodes]; omega
  | ex v p _ =>
    cases v <;> simp [elim, freshAtom, QFFormula.nodes, Formula.nodes] <;> omega

theorem elim_clauses_nodes_le {σ : Signature} (total : Nat) (p : Formula σ) (next : Nat)
    (h : next + countEx p ≤ total) :
    (∀ u ∈ (elim total p next h).univs, u.nodes ≤ p.nodes + 5) ∧
    (∀ β ∈ (elim total p next h).obls, β.nodes ≤ p.nodes + 5) := by
  induction p generalizing next with
  | falsum | eq | lt | rel => simp [elim]
  | neg p ih =>
    obtain ⟨hu, ho⟩ := ih next h
    refine ⟨fun u hmem => ?_, fun β hmem => ?_⟩
    · have := hu u hmem; simp [Formula.nodes]; omega
    · have := ho β hmem; simp [Formula.nodes]; omega
  | and p q ip iq =>
    obtain ⟨hu1, ho1⟩ := ip next (by simp [countEx] at h; omega)
    obtain ⟨hu2, ho2⟩ := iq (next + countEx p) (by simp [countEx] at h; omega)
    constructor
    · intro u hmem
      simp only [elim, List.mem_append] at hmem
      rcases hmem with h1 | h2
      · have := hu1 u h1; simp [Formula.nodes]; omega
      · have := hu2 u h2; simp [Formula.nodes]; omega
    · intro β hmem
      simp only [elim, List.mem_append] at hmem
      rcases hmem with h1 | h2
      · have := ho1 β h1; simp [Formula.nodes]; omega
      · have := ho2 β h2; simp [Formula.nodes]; omega
  | ex v p ih =>
    obtain ⟨hu, ho⟩ := ih (next + 1) (by simp [countEx] at h; omega)
    have hqf := elim_qf_nodes_le total p (next + 1) (by simp [countEx] at h; omega)
    cases v
    · constructor
      · intro u hmem
        simp only [elim, List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · simp [QFFormula.imp, QFFormula.or, QFFormula.nodes, freshAtom,
            QFFormula.swapVar_nodes, Formula.nodes]; omega
        · have := hu u hmem; simp [Formula.nodes]; omega
      · intro β hmem
        simp only [elim, List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · simp [QFFormula.imp, QFFormula.or, QFFormula.nodes, freshAtom,
            QFFormula.swapVar_nodes, Formula.nodes]; omega
        · have := ho β hmem; simp [Formula.nodes]; omega
    · constructor
      · intro u hmem
        simp only [elim, List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · simp [QFFormula.imp, QFFormula.or, QFFormula.nodes, freshAtom, Formula.nodes]; omega
        · have := hu u hmem; simp [Formula.nodes]; omega
      · intro β hmem
        simp only [elim, List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · simp [QFFormula.imp, QFFormula.or, QFFormula.nodes, freshAtom, Formula.nodes]; omega
        · have := ho β hmem; simp [Formula.nodes]; omega

/-! ### Soundness: restricting an extended Scott model recovers a model of `φ` -/

abbrev restrictModel {σ : Signature} {total : Nat} (M : Model.{u} (extSig σ total)) : Model.{u} σ where
  Domain := M.Domain
  nonempty := M.nonempty
  lt := M.lt
  rel r args := M.rel (origRel r) (fun i => args (i.cast (origRel_arity r)))
  irrefl := M.irrefl
  trans := M.trans

theorem elim_sound {σ : Signature} {total : Nat} (M : Model.{u} (extSig σ total))
    (p : Formula σ) (next : Nat) (h : next + countEx p ≤ total)
    (huniv : ∀ u ∈ (elim total p next h).univs, ∀ a b, QFFormula.Holds M (assignPair a b) u)
    (hobl : ∀ β ∈ (elim total p next h).obls, ∀ a, ∃ b, QFFormula.Holds M (assignPair a b) β) :
    ∀ e : Assignment M.Domain,
      QFFormula.Holds M e (elim total p next h).qf ↔ FO2PO.Holds (restrictModel M) e p := by
  induction p generalizing next with
  | falsum | eq | lt => intro e; rfl
  | rel r args => intro e; rfl
  | neg p ih =>
    intro e
    exact not_congr (ih next h huniv hobl e)
  | and p q ip iq =>
    intro e
    have h1 := ip next (by simp [countEx] at h; omega)
      (fun u hu => huniv u (List.mem_append_left _ hu))
      (fun β hβ => hobl β (List.mem_append_left _ hβ)) e
    have h2 := iq (next + countEx p) (by simp [countEx] at h; omega)
      (fun u hu => huniv u (List.mem_append_right _ hu))
      (fun β hβ => hobl β (List.mem_append_right _ hβ)) e
    exact and_congr h1 h2
  | ex v p ih =>
    have hsub : next + 1 + countEx p ≤ total := by simp [countEx] at h; omega
    have hlt : next < total := by simp [countEx] at h; omega
    cases v
    · have hp := ih (next + 1) hsub
        (fun u hu => huniv u (List.mem_cons_of_mem _ hu))
        (fun β hβ => hobl β (List.mem_cons_of_mem _ hβ))
      have hheadU := huniv _ (List.mem_cons_self ..)
      have hheadO := hobl _ (List.mem_cons_self ..)
      intro e
      change freshHolds M next hlt (e .y) ↔ ∃ d, FO2PO.Holds (restrictModel M) (update e .x d) p
      constructor
      · intro hP
        obtain ⟨d, hd⟩ := hheadO (e .y)
        have hbody := ((QFFormula.holds_imp M _ _ _).mp hd) hP
        have hswap := (QFFormula.holds_swapVar_pair M (e .y) d _).mp hbody
        exact ⟨d, by rw [update_x_eq_assignPair]; exact (hp (assignPair d (e .y))).mp hswap⟩
      · rintro ⟨d, hd⟩
        rw [update_x_eq_assignPair] at hd
        have hqf := (hp (assignPair d (e .y))).mpr hd
        have hswap := (QFFormula.holds_swapVar_pair M (e .y) d _).mpr hqf
        exact ((QFFormula.holds_imp M _ _ _).mp (hheadU (e .y) d)) hswap
    · have hp := ih (next + 1) hsub
        (fun u hu => huniv u (List.mem_cons_of_mem _ hu))
        (fun β hβ => hobl β (List.mem_cons_of_mem _ hβ))
      have hheadU := huniv _ (List.mem_cons_self ..)
      have hheadO := hobl _ (List.mem_cons_self ..)
      intro e
      change freshHolds M next hlt (e .x) ↔ ∃ d, FO2PO.Holds (restrictModel M) (update e .y d) p
      constructor
      · intro hP
        obtain ⟨d, hd⟩ := hheadO (e .x)
        have hbody := ((QFFormula.holds_imp M _ _ _).mp hd) hP
        exact ⟨d, by rw [update_y_eq_assignPair]; exact (hp (assignPair (e .x) d)).mp hbody⟩
      · rintro ⟨d, hd⟩
        rw [update_y_eq_assignPair] at hd
        have hqf := (hp (assignPair (e .x) d)).mpr hd
        exact ((QFFormula.holds_imp M _ _ _).mp (hheadU (e .x) d)) hqf

theorem scottify_sound {σ : Signature} (φ : Formula.Sentence σ) :
    ScottSat.{u} (scottify φ) → FO2PO.Satisfiable.{u} φ := by
  rintro ⟨M, huniv, hobl⟩
  have hall : ∀ a b, ∀ u ∈ (elim (countEx φ.1) φ.1 0 (by omega)).qf ::
      (elim (countEx φ.1) φ.1 0 (by omega)).univs,
      QFFormula.Holds M (assignPair a b) u :=
    fun a b => (QFFormula.holds_conjoinAll M (assignPair a b) _).mp (huniv a b)
  refine ⟨restrictModel M, fun e => ?_⟩
  have hiff := elim_sound M φ.1 0 (by omega)
    (fun u hu a b => hall a b u (List.mem_cons_of_mem _ hu)) hobl e
  apply hiff.mp
  rw [← assignPair_eq e]
  exact hall (e .x) (e .y) _ (List.mem_cons_self ..)

/-! ### Completeness: expanding a model with semantic Skolem/definitional predicates -/

def evalFresh {σ : Signature} (M : Model.{u} σ) :
    Formula σ → Nat → Nat → M.Domain → Prop
  | .falsum, _, _, _ => False
  | .eq .., _, _, _ => False
  | .lt .., _, _, _ => False
  | .rel .., _, _, _ => False
  | .neg p, next, idx, d => evalFresh M p next idx d
  | .and p q, next, idx, d =>
      if idx < next + countEx p then evalFresh M p next idx d
      else evalFresh M q (next + countEx p) idx d
  | .ex v p, next, idx, d =>
      if idx = next then
        match v with
        | .y => ∃ b, FO2PO.Holds M (assignPair d b) p
        | .x => ∃ b, FO2PO.Holds M (assignPair b d) p
      else evalFresh M p (next + 1) idx d

abbrev expandModel {σ : Signature} (M : Model.{u} σ) (total : Nat)
    (fresh : Nat → M.Domain → Prop) : Model.{u} (extSig σ total) where
  Domain := M.Domain
  nonempty := M.nonempty
  lt := M.lt
  rel r args :=
    if h : r.val < σ.length then
      M.rel ⟨r.val, h⟩ (fun i => args ⟨i.val, by
        have hlen : (extSig σ total).get r = σ.get ⟨r.val, h⟩ := by
          change (σ ++ List.replicate total 1)[r.val]'r.isLt = σ[r.val]'h
          exact List.getElem_append_left h
        rw [hlen]; exact i.isLt⟩)
    else
      fresh (r.val - σ.length) (args ⟨0, by
        have hge : σ.length ≤ r.val := Nat.le_of_not_lt h
        have hlt : r.val - σ.length < total := by
          have hr := r.isLt; simp [extSig] at hr; omega
        have har : (extSig σ total).get r = 1 := by
          change (σ ++ List.replicate total 1)[r.val]'r.isLt = 1
          rw [List.getElem_append_right hge]
          exact List.getElem_replicate (by simp [hlt])
        rw [har]; decide⟩)
  irrefl := M.irrefl
  trans := M.trans

theorem expandModel_origRel {σ : Signature} (M : Model.{u} σ) (total : Nat)
    (fresh : Nat → M.Domain → Prop) (r : Fin σ.length) (args : Fin (σ.get r) → M.Domain) :
    (expandModel M total fresh).rel (origRel r) (fun i => args (i.cast (origRel_arity r))) ↔
      M.rel r args := by
  simp [origRel, r.isLt]
  rfl

theorem expandModel_freshHolds {σ : Signature} (M : Model.{u} σ) (total : Nat)
    (fresh : Nat → M.Domain → Prop) (idx : Nat) (h : idx < total) (d : M.Domain) :
    freshHolds (expandModel M total fresh) idx h d ↔ fresh idx d := by
  unfold freshHolds expandModel
  have hge : ¬ (σ.length + idx < σ.length) := by omega
  have hsub : σ.length + idx - σ.length = idx := Nat.add_sub_cancel_left ..
  simp only [freshRel, hge, dite_false, hsub]

theorem elim_complete {σ : Signature} {total : Nat} (M : Model.{u} σ)
    (fresh : Nat → M.Domain → Prop) (p : Formula σ) (next : Nat)
    (h : next + countEx p ≤ total)
    (hagree : ∀ idx, next ≤ idx → idx < next + countEx p →
      ∀ d, fresh idx d ↔ evalFresh M p next idx d) :
    (∀ e : Assignment M.Domain,
      QFFormula.Holds (expandModel M total fresh) e (elim total p next h).qf ↔ FO2PO.Holds M e p) ∧
    (∀ u ∈ (elim total p next h).univs, ∀ a b,
      QFFormula.Holds (expandModel M total fresh) (assignPair a b) u) ∧
    (∀ β ∈ (elim total p next h).obls, ∀ a, ∃ b,
      QFFormula.Holds (expandModel M total fresh) (assignPair a b) β) := by
  induction p generalizing next with
  | falsum | eq | lt => exact ⟨fun _ => Iff.rfl, by simp [elim], by simp [elim]⟩
  | rel r args =>
    refine ⟨fun e => ?_, by simp [elim], by simp [elim]⟩
    simpa only [elim, QFFormula.Holds, FO2PO.Holds] using
      expandModel_origRel M total fresh r (fun i => e (args i))
  | neg p ih =>
    obtain ⟨hqf, hu, ho⟩ := ih next h hagree
    exact ⟨fun e => not_congr (hqf e), hu, ho⟩
  | and p q ip iq =>
    have h1 : next + countEx p ≤ total := by simp [countEx] at h; omega
    have h2 : next + countEx p + countEx q ≤ total := by simp [countEx] at h; omega
    obtain ⟨hqf1, hu1, ho1⟩ := ip next h1 fun idx hlo hhi d => by
      have ha := hagree idx hlo (by simp [countEx]; omega) d
      simpa [evalFresh, hhi] using ha
    obtain ⟨hqf2, hu2, ho2⟩ := iq (next + countEx p) h2 fun idx hlo hhi d => by
      have ha := hagree idx (by omega) (by simp [countEx]; omega) d
      have hnlt : ¬ idx < next + countEx p := by omega
      simpa [evalFresh, hnlt] using ha
    refine ⟨fun e => and_congr (hqf1 e) (hqf2 e), ?_, ?_⟩
    · intro u hmem a b
      rcases List.mem_append.mp hmem with hmem1 | hmem2
      · exact hu1 u hmem1 a b
      · exact hu2 u hmem2 a b
    · intro β hmem a
      rcases List.mem_append.mp hmem with hmem1 | hmem2
      · exact ho1 β hmem1 a
      · exact ho2 β hmem2 a
  | ex v p ih =>
    have hsub : next + 1 + countEx p ≤ total := by simp [countEx] at h; omega
    have hlt : next < total := by simp [countEx] at h; omega
    obtain ⟨hqf, hu, ho⟩ := ih (next + 1) hsub fun idx hlo hhi d => by
      have ha := hagree idx (by omega) (by simp [countEx]; omega) d
      have hne : idx ≠ next := by omega
      simpa [evalFresh, hne] using ha
    have hself : ∀ d, freshHolds (expandModel M total fresh) next hlt d ↔
        match v with
        | .y => ∃ b, FO2PO.Holds M (assignPair d b) p
        | .x => ∃ b, FO2PO.Holds M (assignPair b d) p := by
      intro d
      rw [expandModel_freshHolds]
      have ha := hagree next (Nat.le_refl _) (by simp [countEx]; omega) d
      cases v <;> simpa [evalFresh] using ha
    cases v
    · refine ⟨?_, ?_, ?_⟩
      · intro e
        change freshHolds (expandModel M total fresh) next hlt (e .y) ↔ _
        rw [hself (e .y)]
        apply exists_congr; intro d
        rw [update_x_eq_assignPair]
      · intro u hmem a b
        rcases List.mem_cons.mp hmem with rfl | hmem
        · apply (QFFormula.holds_imp _ _ _ _).mpr
          intro hbody
          have hswap := (QFFormula.holds_swapVar_pair _ a b _).mp hbody
          have hp := (hqf (assignPair b a)).mp hswap
          exact (hself a).mpr ⟨b, hp⟩
        · exact hu u hmem a b
      · intro β hmem a
        rcases List.mem_cons.mp hmem with rfl | hmem
        · classical
          by_cases hP : freshHolds (expandModel M total fresh) next hlt a
          · obtain ⟨b, hb⟩ := (hself a).mp hP
            refine ⟨b, (QFFormula.holds_imp _ _ _ _).mpr fun _ => ?_⟩
            exact (QFFormula.holds_swapVar_pair _ a b _).mpr ((hqf (assignPair b a)).mpr hb)
          · exact ⟨a, (QFFormula.holds_imp _ _ _ _).mpr fun h' => False.elim (hP h')⟩
        · exact ho β hmem a
    · refine ⟨?_, ?_, ?_⟩
      · intro e
        change freshHolds (expandModel M total fresh) next hlt (e .x) ↔ _
        rw [hself (e .x)]
        apply exists_congr; intro d
        rw [update_y_eq_assignPair]
      · intro u hmem a b
        rcases List.mem_cons.mp hmem with rfl | hmem
        · apply (QFFormula.holds_imp _ _ _ _).mpr
          intro hbody
          have hp := (hqf (assignPair a b)).mp hbody
          exact (hself a).mpr ⟨b, hp⟩
        · exact hu u hmem a b
      · intro β hmem a
        rcases List.mem_cons.mp hmem with rfl | hmem
        · classical
          by_cases hP : freshHolds (expandModel M total fresh) next hlt a
          · obtain ⟨b, hb⟩ := (hself a).mp hP
            exact ⟨b, (QFFormula.holds_imp _ _ _ _).mpr fun _ => (hqf (assignPair a b)).mpr hb⟩
          · exact ⟨a, (QFFormula.holds_imp _ _ _ _).mpr fun h' => False.elim (hP h')⟩
        · exact ho β hmem a

theorem scottify_complete {σ : Signature} (φ : Formula.Sentence σ) :
    FO2PO.Satisfiable.{u} φ → ScottSat.{u} (scottify φ) := by
  rintro ⟨M, hM⟩
  let total := countEx φ.1
  let fresh := evalFresh M φ.1 0
  obtain ⟨hqf, hu, ho⟩ := elim_complete (total := total) M fresh φ.1 0 (by omega)
    (fun _ _ _ _ => Iff.rfl)
  refine ⟨expandModel M total fresh, ?_, ho⟩
  intro a b
  apply (QFFormula.holds_conjoinAll _ _ _).mpr
  intro u hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact (hqf (assignPair a b)).mpr (hM (assignPair a b))
  · exact hu u hmem a b

/-- Main Scottification equivalence: general satisfiability is preserved by
executable translation into Scott normal form. -/
theorem satisfiable_scottify {σ : Signature} (φ : Formula.Sentence σ) :
    FO2PO.Satisfiable.{u} φ ↔ ScottSat.{u} (scottify φ) :=
  ⟨scottify_complete φ, scottify_sound φ⟩

end FO2PO.Scott

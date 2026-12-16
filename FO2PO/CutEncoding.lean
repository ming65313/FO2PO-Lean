import FO2PO.TreeEmbedding

/-! Faithful boundary codes for an enumerated family of actual chain cuts. -/

namespace FO2PO.CutEncoding

open NormalForm Cuts ModelPrep OrbitPairs Reconstruction

universe u v

/-- A register value and an endpoint bit, ordered lexicographically with
the open code preceding the closed code at the same register value. -/
structure Code where
  boundary : List Bool
  closed : Bool

def Code.Includes (c : Code) (rank : List Bool) : Prop :=
  treeLt rank c.boundary ∨ (c.closed = true ∧ rank = c.boundary)

def Code.LE (a b : Code) : Prop :=
  treeLt a.boundary b.boundary ∨
    (a.boundary = b.boundary ∧ (a.closed = false ∨ b.closed = true))

theorem Code.includes_mono {a b : Code} {r : List Bool} (hle : a.LE b) (hr : a.Includes r) :
    b.Includes r := by
  rcases hle with h | ⟨he, hf⟩
  · rcases hr with ha | ⟨_, ha⟩
    · exact Or.inl (treeLt_trans ha h)
    · exact Or.inl (ha.symm ▸ h)
  · rcases hr with ha | ⟨ha, hr⟩
    · exact Or.inl (he ▸ ha)
    · exact Or.inr ⟨hf.elim (fun h => by simp [ha] at h) id, hr.trans he⟩

variable {k : Nat} {M : ColoredOrder.{u} k} (S : Chain M)

private theorem before_strict_iff {a b : S.Point} :
    S.cutOrder.lt (S.pointBefore a) (S.pointBefore b) ↔ M.lt a.1 b.1 := by
  constructor
  · rintro ⟨hin, x, hxb, hxa⟩
    rcases S.total a.2 b.2 with he | hab | hba
    · change M.lt x.val b.val at hxb
      change ¬ M.lt x.val a.val at hxa
      rw [he] at hxa
      exact False.elim (hxa hxb)
    · exact hab
    · exact False.elim (hxa (M.trans hxb hba))
  · intro h
    exact ⟨fun {_} hs => M.trans hs h, a, h, M.irrefl _⟩

private theorem before_injective {a b : S.Point}
    (h : S.pointBefore a = S.pointBefore b) : a = b := by
  rcases S.total a.2 b.2 with he | hab | hba
  · exact Subtype.ext he
  · have hl := (before_strict_iff S).mpr hab
    rw [h] at hl
    exact False.elim (S.cutOrder.irrefl _ hl)
  · have hl := (before_strict_iff S).mpr hba
    rw [h] at hl
    exact False.elim (S.cutOrder.irrefl _ hl)

/-- Whether the cut has a greatest point. Expressing this with through-cuts
also specifies which member becomes the boundary of a closed code. -/
private def Attained (C : S.Cut) : Prop := ∃ x : S.Point, C = S.pointThrough x

private noncomputable def key (C : S.Cut) : S.Cut := by
  classical
  exact if h : Attained S C then S.pointBefore (Classical.choose h) else C

private noncomputable def endpoint (C : S.Cut) : Bool := by
  classical
  exact decide (Attained S C)

private theorem key_cases (C : S.Cut) :
    (key S C = C ∧ endpoint S C = false) ∨
      ∃ x : S.Point, C = S.pointThrough x ∧ key S C = S.pointBefore x ∧ endpoint S C = true := by
  classical
  by_cases h : Attained S C
  · exact Or.inr ⟨Classical.choose h, Classical.choose_spec h, by simp [key, h],
      by simp [endpoint, h]⟩
  · exact Or.inl ⟨by simp [key, h], by simp [endpoint, h]⟩

private theorem membership_iff_before (C : S.Cut) (x : S.Point) :
    C.1 x ↔ S.cutOrder.lt (S.pointBefore x) C := by
  constructor
  · intro hx
    exact ⟨fun {_} ht => C.2 ht hx, x, hx, M.irrefl _⟩
  · rintro ⟨_, t, ht, hn⟩
    rcases S.total x.2 t.2 with he | hl | hl
    · exact (Subtype.ext he : x = t).symm ▸ ht
    · exact C.2 hl ht
    · exact (hn hl).elim

private theorem membership_iff_key (C : S.Cut) (x : S.Point) :
    C.1 x ↔
      S.cutOrder.lt (S.pointBefore x) (key S C) ∨
        (endpoint S C = true ∧ S.pointBefore x = key S C) := by
  rcases key_cases S C with ⟨hk, hf⟩ | ⟨y, hy, hk, hf⟩
  · simpa only [hk, hf, Bool.false_eq_true, false_and, or_false] using
      membership_iff_before S C x
  · rw [hk, hf, hy]
    constructor
    · rintro (h | h)
      · exact Or.inr ⟨rfl, congrArg S.pointBefore (Subtype.ext h)⟩
      · exact Or.inl ((before_strict_iff S).mpr h)
    · rintro (h | ⟨_, h⟩)
      · exact Or.inr ((before_strict_iff S).mp h)
      · exact Or.inl (congrArg Subtype.val (before_injective S h))

private theorem key_included (C : S.Cut) : Included (key S C).1 C.1 := by
  rcases key_cases S C with ⟨hk, _⟩ | ⟨x, hx, hk, _⟩
  · rw [hk]
    exact fun {_} h => h
  · rw [hk, hx]
    exact fun {_} h => Or.inr h

private theorem included_key_le {A B : S.Cut} (h : Included A.1 B.1) :
    S.cutOrder.le (key S A) (key S B) := by
  have hb : Included (key S A).1 (key S B).1 := by
    rcases key_cases S B with ⟨hk, _⟩ | ⟨b, hb, hk, _⟩
    · rw [hk]
      exact fun {_} hx => h (key_included S A hx)
    · by_cases hA : A.1 b
      · have he : A = B := by
          apply Subtype.ext
          funext x
          apply propext
          refine ⟨fun hx => h hx, ?_⟩
          rw [hb]
          rintro (he | hlt)
          · exact (Subtype.ext he : x = b).symm ▸ hA
          · exact A.2 hlt hA
        rw [he]
        exact fun {_} hx => hx
      · rw [hk]
        intro x hx
        have hAx := key_included S A hx
        rcases S.total x.2 b.2 with he | hlt | hgt
        · exact (hA ((Subtype.ext he : x = b) ▸ hAx)).elim
        · exact hlt
        · exact (hA (A.2 hgt hAx)).elim
  rcases S.cutOrder.total (key S A) (key S B) with he | hl | ⟨_, t, ht, hn⟩
  · exact Or.inl he
  · exact Or.inr hl
  · exact False.elim (hn (hb ht))

private theorem included_endpoint {A B : S.Cut} (h : Included A.1 B.1)
    (he : key S A = key S B) : endpoint S A = false ∨ endpoint S B = true := by
  rcases key_cases S A with ⟨_, ha⟩ | ⟨a, ha, hka, _⟩
  · exact Or.inl ha
  · rcases key_cases S B with ⟨hkb, _⟩ | ⟨_, _, _, hb⟩
    · rw [hka, hkb] at he
      have ha' : A.1 a := by
        rw [ha]
        exact Or.inl rfl
      have hb' := h ha'
      rw [← he] at hb'
      exact False.elim (M.irrefl _ hb')
    · exact Or.inr hb

private abbrev Keys {Y : Type v} (C : Y → S.Cut) :=
  { b : S.Cut // (∃ i, key S (C i) = b) ∨ (∃ x : S.Point, S.pointBefore x = b) }

private noncomputable def cutKey {Y : Type v} (C : Y → S.Cut) (i : Y) : Keys S C :=
  ⟨key S (C i), Or.inl ⟨i, rfl⟩⟩

private def pointKey {Y : Type v} (C : Y → S.Cut) (x : S.Point) : Keys S C :=
  ⟨S.pointBefore x, Or.inr ⟨x, rfl⟩⟩

private noncomputable def enumerateKeys {Y : Type v}
    (E : Enumeration M.Domain) (F : Enumeration Y) (C : Y → S.Cut) :
    Enumeration (Keys S C) := by
  classical
  let fromPoint (n : Nat) : Keys S C :=
    if h : S.mem (E.get n) then pointKey S C ⟨_, h⟩ else cutKey S C (F.get 0)
  let get (i : Nat) := if i % 2 = 0 then cutKey S C (F.get (i / 2)) else fromPoint (i / 2)
  refine ⟨get, ?_⟩
  rintro ⟨b, h⟩
  rcases h with ⟨i, hi⟩ | ⟨x, hx⟩
  · obtain ⟨n, hn⟩ := F.covers i
    refine ⟨2 * n, Subtype.ext ?_⟩
    have hm : (2 * n) % 2 = 0 := by omega
    have hd : (2 * n) / 2 = n := by omega
    change (get (2 * n)).val = b
    simp only [get, hm, ite_true, hd, hn, cutKey]
    exact hi
  · obtain ⟨n, hn⟩ := E.covers x.val
    refine ⟨2 * n + 1, Subtype.ext ?_⟩
    have hm : ¬ (2 * n + 1) % 2 = 0 := by omega
    have hd : (2 * n + 1) / 2 = n := by omega
    change (get (2 * n + 1)).val = b
    simp only [get, hm, ite_false, hd, fromPoint, hn, x.property, dite_true, pointKey]
    exact hx


private theorem through_injective {a b : S.Point}
    (h : S.pointThrough a = S.pointThrough b) : a = b := by
  have haa : (S.pointThrough a).1 a := Or.inl rfl
  have hbb : (S.pointThrough b).1 b := Or.inl rfl
  have hab := h ▸ haa
  have hba := h.symm ▸ hbb
  rcases hab with he | hl
  · exact Subtype.ext he
  · rcases hba with he | hl'
    · change M.lt a.val b.val at hl
      rw [he] at hl
      exact False.elim (M.irrefl _ hl)
    · exact False.elim (M.irrefl _ (M.trans hl hl'))

private theorem before_unattained (x : S.Point)
    (dense : ∀ a b : S.Point, M.lt a.1 b.1 →
      ∃ c : S.Point, M.lt a.1 c.1 ∧ M.lt c.1 b.1) :
    ¬ Attained S (S.pointBefore x) := by
  rintro ⟨y, hy⟩
  have hyy : (S.pointThrough y).1 y := Or.inl rfl
  have hyx : (S.pointBefore x).1 y := hy.symm ▸ hyy
  obtain ⟨z, hyz, hzx⟩ := dense y x hyx
  have hz : (S.pointThrough y).1 z := hy ▸ (show (S.pointBefore x).1 z from hzx)
  rcases hz with he | hzy
  · rw [he] at hyz
    exact M.irrefl _ hyz
  · exact M.irrefl _ (M.trans hyz hzy)

/-- The ranks and codes share a single comparison domain. On a dense chain
the two cuts adjacent to a point have the same boundary and distinct bits. -/
structure ExactCodes {Y : Type v} (C : Y → S.Cut) where
  rank : S.Point → List Bool
  code : Y → Code
  rank_lt : ∀ a b, M.lt a.1 b.1 ↔ treeLt (rank a) (rank b)
  member : ∀ i x, (C i).1 x ↔ (code i).Includes (rank x)
  included : ∀ i j, Included (C i).1 (C j).1 ↔ (code i).LE (code j)
  through : ∀ i x, C i = S.pointThrough x → code i = ⟨rank x, true⟩
  before : (∀ a b : S.Point, M.lt a.1 b.1 → ∃ c : S.Point, M.lt a.1 c.1 ∧ M.lt c.1 b.1) →
    ∀ i x, C i = S.pointBefore x → code i = ⟨rank x, false⟩

/-- Simultaneous strict ranks, exact membership codes, and exact raw code
order for any enumerated family of cuts on an enumerated model. The same
construction covers a protected chain that is empty or a singleton. -/
theorem exists_exact_codes {Y : Type v} (E : Enumeration M.Domain) (F : Enumeration Y)
    (C : Y → S.Cut) :
    Nonempty (ExactCodes S C) := by
  classical
  let R (a b : Keys S C) := S.cutOrder.lt a.val b.val
  obtain ⟨f, hf, ho⟩ := exists_treeEmbedding (enumerateKeys S E F C) R
    (fun x => S.cutOrder.irrefl x.val) (fun {_ _ _} => S.cutOrder.trans) (by
      intro a b hab
      rcases S.cutOrder.total a.val b.val with he | hlt | hgt
      · exact False.elim (hab (Subtype.ext he))
      · exact Or.inl hlt
      · exact Or.inr hgt)
  let r (x : S.Point) := f (pointKey S C x)
  let c (i : Y) : Code := ⟨f (cutKey S C i), endpoint S (C i)⟩
  have order (a b : Keys S C) : S.cutOrder.lt a.val b.val ↔ treeLt (f a) (f b) := ho a b
  have equal (a b : Keys S C) : a.val = b.val ↔ f a = f b :=
    ⟨fun h => congrArg f (Subtype.ext h), fun h => congrArg Subtype.val (hf h)⟩
  have mem (i : Y) (x : S.Point) : (C i).1 x ↔ (c i).Includes (r x) := by
    rw [membership_iff_key S]
    exact or_congr (order (pointKey S C x) (cutKey S C i))
      (and_congr Iff.rfl (equal (pointKey S C x) (cutKey S C i)))
  constructor
  refine ⟨r, c, fun a b => (before_strict_iff S).symm.trans
    (order (pointKey S C a) (pointKey S C b)), mem, ?_, ?_, ?_⟩
  · intro i j
    constructor
    · intro h
      rcases included_key_le S h with he | hl
      · exact Or.inr ⟨(equal (cutKey S C i) (cutKey S C j)).mp he, included_endpoint S h he⟩
      · exact Or.inl ((order (cutKey S C i) (cutKey S C j)).mp hl)
    · intro h x hx
      exact (mem j x).mpr (Code.includes_mono h ((mem i x).mp hx))
  · intro i x hx
    have h : Attained S (C i) := ⟨x, hx⟩
    have ha : Classical.choose h = x :=
      through_injective S ((Classical.choose_spec h).symm.trans hx)
    have he : (cutKey S C i).val = (pointKey S C x).val := by
      simpa [cutKey, pointKey, key, h] using congrArg S.pointBefore ha
    change Code.mk (f (cutKey S C i)) (endpoint S (C i)) = ⟨f (pointKey S C x), true⟩
    rw [(equal (cutKey S C i) (pointKey S C x)).mp he]
    simp [endpoint, h]
  · intro dense i x hx
    have h : ¬ Attained S (C i) := hx.symm ▸ before_unattained S x dense
    have he : (cutKey S C i).val = (pointKey S C x).val := by
      simpa [cutKey, pointKey, key, h] using hx
    change Code.mk (f (cutKey S C i)) (endpoint S (C i)) = ⟨f (pointKey S C x), false⟩
    rw [(equal (cutKey S C i) (pointKey S C x)).mp he]
    simp [endpoint, h]


/-- The cut comparison used on the finite order type of a register window. -/
def leRanks (a b : Nat) (leftClosed rightClosed : Bool) : Bool :=
  decide (a < b) || ((a == b) && (!leftClosed || rightClosed))

theorem leRanks_orderType_iff (n : Nat) (v : Fin n → List Bool)
    (i j : Fin n) (leftClosed rightClosed : Bool) :
    leRanks (TreeRegisters.rankOfCode n (TreeRegisters.orderType n v) i).val
      (TreeRegisters.rankOfCode n (TreeRegisters.orderType n v) j).val
      leftClosed rightClosed = true ↔
      Code.LE ⟨v i, leftClosed⟩ ⟨v j, rightClosed⟩ := by
  have hEq := TreeRegisters.rankOfCode_orderType_eq_iff n v i j
  have hVal : (TreeRegisters.rankOfCode n (TreeRegisters.orderType n v) i).val =
      (TreeRegisters.rankOfCode n (TreeRegisters.orderType n v) j).val ↔ v i = v j :=
    ⟨fun h => hEq.mp (Fin.ext h), fun h => congrArg Fin.val (hEq.mpr h)⟩
  simp [leRanks, Code.LE, TreeRegisters.rankOfCode_orderType_lt_iff, hVal]

private def actualCut (p : M.Domain × Bool) : S.Cut :=
  if p.2 then ⟨S.hi p.1, S.hi_initial p.1⟩ else ⟨S.lo p.1, S.lo_initial p.1⟩

private def enumeratePairs {X : Type u} (E : Enumeration X) : Enumeration (X × Bool) where
  get n := (E.get (n / 2), n % 2 == 1)
  covers := by
    rintro ⟨a, b⟩
    obtain ⟨i, hi⟩ := E.covers a
    cases b
    · refine ⟨2 * i, ?_⟩
      have hd : (2 * i) / 2 = i := by omega
      have hm : (2 * i) % 2 = 0 := by omega
      simp [hd, hm, hi]
    · refine ⟨2 * i + 1, ?_⟩
      have hd : (2 * i + 1) / 2 = i := by omega
      have hm : (2 * i + 1) % 2 = 1 := by omega
      simp [hd, hm, hi]

variable {I : NormalForm.Input} {K : ColoredOrder.{u} I.colors}

abbrev ProfileCodes (hK : Models I K) :=
  ∀ t : Fin I.colors, ExactCodes (LinearExtension.protectedChain hK t)
    (actualCut (LinearExtension.protectedChain hK t))

theorem exists_profileCodes (hK : Models I K) (E : Enumeration K.Domain) :
    Nonempty (ProfileCodes hK) := by
  classical
  exact ⟨fun t => Classical.choice
    (exists_exact_codes (LinearExtension.protectedChain hK t) E (enumeratePairs E) _)⟩

namespace ProfileCodes

variable {hK : Models I K} (D : ProfileCodes hK)

def lo (a : K.Domain) (t : Fin I.colors) : Code := (D t).code (a, false)
def hi (a : K.Domain) (t : Fin I.colors) : Code := (D t).code (a, true)

theorem lo_member (a : K.Domain) {t : Fin I.colors}
    (x : (LinearExtension.protectedChain hK t).Point) :
    K.lt x.1 a ↔ (D.lo a t).Includes ((D t).rank x) :=
  (D t).member (a, false) x

theorem hi_member (a : K.Domain) {t : Fin I.colors}
    (x : (LinearExtension.protectedChain hK t).Point) :
    ¬ K.lt a x.1 ↔ (D.hi a t).Includes ((D t).rank x) :=
  (D t).member (a, true) x

private theorem dense_of_regular (hreg : DenseProtectedChains I K)
    {t : Fin I.colors} (ht : chainSpecified I t)
    (a b : (LinearExtension.protectedChain hK t).Point) (hab : K.lt a.val b.val) :
    ∃ c : (LinearExtension.protectedChain hK t).Point, K.lt a.val c.val ∧ K.lt c.val b.val := by
  rcases hreg t ht with hout | ⟨_, _, hden⟩
  · have he := hout _ _ a.property.2 b.property.2
    exact (K.irrefl _ (he ▸ hab)).elim
  · obtain ⟨c, hc, hac, hcb⟩ := hden _ _ a.property.2 b.property.2 hab
    exact ⟨⟨c, ht, hc⟩, hac, hcb⟩

theorem lo_at_anchor (hreg : DenseProtectedChains I K) {t : Fin I.colors}
    (x : (LinearExtension.protectedChain hK t).Point) :
    D.lo x.1 t = ⟨(D t).rank x, false⟩ :=
  (D t).before (dense_of_regular hreg x.property.1) (x.1, false) x rfl

theorem hi_at_anchor {t : Fin I.colors} (x : (LinearExtension.protectedChain hK t).Point) :
    D.hi x.1 t = ⟨(D t).rank x, true⟩ := by
  apply (D t).through (x.1, true) x
  apply Subtype.ext
  funext y
  exact propext ((LinearExtension.protectedChain hK t).hi_at_member x y)

/-- The cut comparisons in `Q` can use the lexicographic register codes.
The finite label condition `P` and the two anchor guards are the original
ones from reconstruction. -/
theorem q_iff (E : LinearExtension K) (prec : K.Domain → List Bool)
    (hprec : ∀ a b, E.lt a b ↔ treeLt (prec a) (prec b)) (a b : K.Domain) :
    (E.data hK).Q a b ↔
      (E.data hK).P a b ∧
      (∀ t, (D.lo a t).LE (D.lo b t) ∧ (D.hi a t).LE (D.hi b t)) ∧
      (∀ t, (E.data hK).anchor a = some t ∨ (E.data hK).anchor b = some t →
        (D.hi a t).LE (D.lo b t)) ∧
      treeLt (prec a) (prec b) := by
  have mIff : (E.data hK).M a b ↔
      (∀ t, (D.lo a t).LE (D.lo b t) ∧ (D.hi a t).LE (D.hi b t)) := by
    apply forall_congr'
    intro t
    exact and_congr ((D t).included (a, false) (b, false)) ((D t).included (a, true) (b, true))
  have wIff : (E.data hK).W a b ↔
      (∀ t, (E.data hK).anchor a = some t ∨ (E.data hK).anchor b = some t →
        (D.hi a t).LE (D.lo b t)) := by
    constructor
    · intro h t ht
      exact ((D t).included (a, true) (b, false)).mp (ht.elim (h.1 t) (h.2 t))
    · intro h
      exact ⟨fun t ht => ((D t).included (a, true) (b, false)).mpr (h t (Or.inl ht)),
        fun t ht => ((D t).included (a, true) (b, false)).mpr (h t (Or.inr ht))⟩
  exact and_congr Iff.rfl (and_congr mIff (and_congr wIff (hprec a b)))

noncomputable def axisValue (f : K.Domain → List Bool) (t : Fin I.colors) (u : List Bool) :
    List Bool := by
  classical
  let P := (LinearExtension.protectedChain hK t).Point
  exact if h : ∃ x : P, f x.val = u then (D t).rank (Classical.choose h) else []

theorem axisValue_at {f : K.Domain → List Bool} (hf : ∀ {a b}, f a = f b → a = b)
    {t : Fin I.colors} (x : (LinearExtension.protectedChain hK t).Point) :
    D.axisValue f t (f x.val) = (D t).rank x := by
  classical
  have h : ∃ y : (LinearExtension.protectedChain hK t).Point, f y.val = f x.val := ⟨x, rfl⟩
  have he : Classical.choose h = x := Subtype.ext (hf (Classical.choose_spec h))
  simp [axisValue, h, he]

open ProtectedChainPlan in
/-- Install the cut ranks in the original rank registers of the chain plan.
Its other original register holds the node's global precedence coordinate. -/
noncomputable def valuation (f : K.Domain → List Bool) : Valuation I :=
  fun u => QueryAllocation.valuation
    (fun j => if h : j.val < I.colors then D.axisValue f ⟨j.val, h⟩ u else u)
    (fun _ _ => [])

open ProtectedChainPlan in
theorem valuation_rank (f : K.Domain → List Bool) (t : Fin I.colors) (u : List Bool) :
    D.valuation f u (QueryAllocation.original (Slots I) (rank t)) = D.axisValue f t u := by
  simp [valuation, rank, t.isLt]

open ProtectedChainPlan in
theorem project_with_cut_ranks (E : LinearExtension K)
    {f : K.Domain → List Bool} (hf : ∀ {a b}, f a = f b → a = b)
    (hprec : ∀ a b, E.lt a b ↔ treeLt (f a) (f b))
    {kind : Fin I.colors → Shape} {q : List Bool → State I}
    (h : ChainProjection I kind q (fun u _ => u))
    (hm : ∀ t u, marked q t u ↔ ∃ a, (LinearExtension.protectedChain hK t).mem a ∧ f a = u) :
    ChainProjection I kind q (D.valuation f) := by
  refine { h with rankOrder := ?_ }
  intro t a b ha hb hab
  obtain ⟨x, hx, rfl⟩ := (hm t a).mp ha
  obtain ⟨y, hy, rfl⟩ := (hm t b).mp hb
  have hxy := reflects_protected_order hK E hx.1 hx.2 hy.2 ((hprec x y).mpr hab)
  rw [D.valuation_rank, D.valuation_rank, D.axisValue_at hf ⟨x, hx⟩, D.axisValue_at hf ⟨y, hy⟩]
  exact ((D t).rank_lt ⟨x, hx⟩ ⟨y, hy⟩).mp hxy

end ProfileCodes

open ProtectedChainPlan in
/-- Obtain the named tree points, exact cut codes, and profile certificate
from one regular model. The rank registers of the projection carry the
ranks used by the cut codes. -/
theorem protected_sat_iff_coded_projection (I : NormalForm.Input)
    (hprot : ProtectedEntanglement I) :
    NormalForm.Satisfiable.{u} I ↔
      ∃ (K : ColoredOrder.{u} I.colors) (hK : Models I K)
        (E : LinearExtension K) (f : K.Domain → List Bool)
        (D : ProfileCodes hK) (kind : Fin I.colors → Shape)
        (q : List Bool → State I),
        DenseProtectedChains I K ∧
        (∀ {a b}, f a = f b → a = b) ∧
        (∀ a b, E.lt a b ↔ treeLt (f a) (f b)) ∧
        ChainProjection I kind q (D.valuation f) ∧
        (∀ t u, marked q t u ↔ ∃ a, (LinearExtension.protectedChain hK t).mem a ∧ f a = u) ∧
        Nonempty (ProfileCertificate I K.Domain (Fin I.colors)
          (fun t => (LinearExtension.protectedChain hK t).Point)) := by
  constructor
  · intro h
    obtain ⟨M, hM, ⟨enum⟩⟩ := (satisfiable_iff_enumerated I).mp h
    let K := densify I M
    have hK := densify_models hM
    have hreg : DenseProtectedChains I K := densify_regular
    let EK : Enumeration K.Domain := densifyEnumeration enum
    obtain ⟨E⟩ := exists_linearExtension K
    obtain ⟨f, hf, hprec⟩ := exists_treeEmbedding EK E.lt E.irrefl
      (fun {_ _ _} => E.trans) (fun {_ _} => E.total)
    obtain ⟨D⟩ := exists_profileCodes hK EK
    let blank : QueryAllocation.Annotation := ⟨.here, false, false, false, false, false, false⟩
    obtain ⟨kind, q, hp, hmark⟩ := exists_projectedChains hK hreg E f hf hprec (fun _ _ => blank)
    have hm (t : Fin I.colors) (u : List Bool) :
        marked q t u ↔ ∃ a, (LinearExtension.protectedChain hK t).mem a ∧ f a = u := by
      rw [hmark]
      exact ⟨fun ⟨ht, a, ha, hu⟩ => ⟨a, ⟨ht, ha⟩, hu⟩,
        fun ⟨a, ⟨ht, ha⟩, hu⟩ => ⟨ht, a, ha, hu⟩⟩
    exact ⟨K, hK, E, f, D, kind, q, hreg, hf, hprec, D.project_with_cut_ranks E hf hprec hp hm, hm,
      ⟨E.extract hK hprot⟩⟩
  · rintro ⟨K, hK, _, _, _, _, _, _, _, _, _, _, _⟩
    exact ⟨K, hK⟩

end FO2PO.CutEncoding

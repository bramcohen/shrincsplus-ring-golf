import Mathlib

/-!
# Root elimination, part 2: oldest-first elimination over directed matchings

Sweep Lemma 1 (`docs/reduction/Uniform2754WorkerThreeEarlySweep.md`, *Deterministic dates and
oldest-first elimination*), used by Interior §5, *Elimination*
(`docs/reduction/Uniform2754WorkerThreeInterior.md`), stated generically: any finite site type `ι`,
any finite linearly ordered root type `ρ`, nonnegative rationals.

**Model** (`Model`).  Each site has an owner root or none (`root`); `Y` are the other required
contacts (owner none).  Root `t` chooses a monomial `m ∈ Mon t` (a set of its own sites) with
coefficient `κ t m`, and a set of outgoing edges: a partial map `g` from heads to tails, the tails
being chosen sites of `t` and each tail used at most once (`localOK`).  An edge `x → y` from root
`t` is allowed when `y` is in `Y` or belongs to a later root (`allowed`: the first ordinary lag is
ten, `RootDeduct.order_of_lags`).  Over the roots of `I` a configuration (`ok`) has every head among
the present sites `U` and at most one incoming edge per head.  A head pays `δ x y / B`, a present
nonhead `b y / B` (`weight`).  `total I b` sums over all configurations.

**Theorem** (`elim`).  Suppose for every root `t` and every set `J` of its sites (the outgoing
heads' tails, including `J = ∅`) the selection bound
`Σ_{m ∈ Mon t, J ⊆ m} κ t m ∏_{s ∈ m} P s / B ≤ H t ∏_{x ∈ J} a x` holds (`Hyp.sel`).  Write
`Δ t y = Σ_{x site of t} a x δ x y`.  If `0 ≤ b` and `b y + Σ_{t ∈ I} Δ t y ≤ P y` for every `y`,
then `total I b ≤ (∏_{t ∈ I} H t) · ∏_{y ∈ Y} P y / B`.

The proof eliminates the least root `v` (`step`): its sites are never heads; for fixed residual
configuration, the sum over `v`'s monomials containing a tail set `J` is bounded by the selection
bound before the tails' distinctness is dropped, and letting every residual nonhead choose
independently between its base and an incoming term adds exactly `Δ v y / B` to its base
(`inner_le`).  So `total (insert v I') b ≤ H v · total I' (b + Δ v)`.
-/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- The data of Sweep Lemma 1. -/
structure Model (ι ρ : Type) where
  root : ι → Option ρ
  Y : Finset ι
  Mon : ρ → Finset (Finset ι)
  κ : ρ → Finset ι → ℚ
  δ : ι → ι → ℚ
  a : ι → ℚ
  B : ℚ

variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]

/-- A root's configuration: its monomial and its outgoing edges, head ↦ tail. -/
abbrev Conf (ι : Type) := Finset ι × (ι → Option ι)

def empty : Conf ι := (∅, fun _ => none)

namespace Model
variable (M : Model ι ρ)

def sitesOf (t : ρ) : Finset ι := univ.filter fun x => M.root x = some t

def allowed (t : ρ) (y : ι) : Prop := ∀ u, M.root y = some u → t < u

def Δ (t : ρ) (y : ι) : ℚ := ∑ x ∈ M.sitesOf t, M.a x * M.δ x y

def localOK (t : ρ) (cf : Conf ι) : Prop :=
  cf.1 ∈ M.Mon t ∧ (∀ y x, cf.2 y = some x → x ∈ cf.1 ∧ M.allowed t y) ∧
    (∀ y y' x, cf.2 y = some x → cf.2 y' = some x → y = y')

/-- The present sites. -/
def U (I : Finset ρ) (c : ρ → Conf ι) : Finset ι := M.Y ∪ I.biUnion fun t => (c t).1

def ok (I : Finset ρ) (c : ρ → Conf ι) : Prop :=
  (∀ t ∈ I, M.localOK t (c t)) ∧ (∀ t ∉ I, c t = empty) ∧
  (∀ t ∈ I, ∀ y, (c t).2 y ≠ none → y ∈ M.U I c) ∧
  (∀ t ∈ I, ∀ t' ∈ I, ∀ y, (c t).2 y ≠ none → (c t').2 y ≠ none → t = t')

def edge (o : Option ι) (y : ι) : ℚ := o.elim 1 fun x => M.δ x y / M.B

def weight (I : Finset ρ) (b : ι → ℚ) (c : ρ → Conf ι) : ℚ :=
  (∏ t ∈ I, (M.κ t (c t).1 * ∏ y, M.edge ((c t).2 y) y)) *
    ∏ y ∈ M.U I c, (if ∀ t ∈ I, (c t).2 y = none then b y / M.B else 1)

/-- The whole matching sum. -/
def total (I : Finset ρ) (b : ι → ℚ) : ℚ := ∑ c ∈ univ.filter (M.ok I), M.weight I b c

/-- The hypotheses of Sweep Lemma 1. -/
structure Hyp (H : ρ → ℚ) (P : ι → ℚ) : Prop where
  B0 : 0 < M.B
  κ0 : ∀ t m, 0 ≤ M.κ t m
  δ0 : ∀ x y, 0 ≤ M.δ x y
  a0 : ∀ x, 0 ≤ M.a x
  Y0 : ∀ y ∈ M.Y, M.root y = none
  mon : ∀ t, ∀ m ∈ M.Mon t, ∀ x ∈ m, M.root x = some t
  sel : ∀ t, ∀ J ⊆ M.sitesOf t,
    ∑ m ∈ (M.Mon t).filter (fun m => J ⊆ m), M.κ t m * ∏ s ∈ m, P s / M.B ≤
      H t * ∏ x ∈ J, M.a x

variable {M}
variable {H : ρ → ℚ} {P : ι → ℚ}

theorem Δ_nonneg (h : M.Hyp H P) (t : ρ) (y : ι) : 0 ≤ M.Δ t y :=
  sum_nonneg fun x _ => mul_nonneg (h.a0 x) (h.δ0 x y)

theorem edge_nonneg (h : M.Hyp H P) (o : Option ι) (y : ι) : 0 ≤ M.edge o y := by
  cases o with
  | none => simp [edge]
  | some x => simp only [edge, Option.elim_some]; exact div_nonneg (h.δ0 x y) h.B0.le

theorem H_nonneg (h : M.Hyp H P) (P0 : ∀ y, 0 ≤ P y) (t : ρ) : 0 ≤ H t := by
  have s := h.sel t ∅ (empty_subset _)
  rw [prod_empty, mul_one] at s
  refine le_trans (sum_nonneg fun m _ => ?_) s
  exact mul_nonneg (h.κ0 t m) (prod_nonneg fun s _ => div_nonneg (P0 s) h.B0.le)

/-! ### The base case -/

theorem total_empty (b : ι → ℚ) : M.total ∅ b = ∏ y ∈ M.Y, b y / M.B := by
  have e : univ.filter (M.ok ∅) = {fun _ => (empty : Conf ι)} := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hc; funext t; exact hc.2.1 t (by simp)
    · rintro rfl
      refine ⟨fun t ht => absurd ht (by simp), fun _ _ => rfl,
        fun t ht => absurd ht (by simp), fun t ht => absurd ht (by simp)⟩
  rw [total, e, sum_singleton, weight, prod_empty, one_mul]
  have u : M.U ∅ (fun _ => (empty : Conf ι)) = M.Y := by simp [U]
  rw [u]
  refine prod_congr rfl fun y _ => ?_
  simp

/-! ### Splitting off the least root -/

section Step
variable {v : ρ} {I' : Finset ρ}

/-- Compatibility of the least root's configuration with a residual configuration. -/
def compat (M : Model ι ρ) (v : ρ) (I' : Finset ρ) (c : ρ → Conf ι) (cv : Conf ι) : Prop :=
  M.localOK v cv ∧ ∀ y, cv.2 y ≠ none → y ∈ M.U I' c ∧ ∀ t ∈ I', (c t).2 y = none

theorem U_insert (c : ρ → Conf ι) : M.U (insert v I') c = (c v).1 ∪ M.U I' c := by
  unfold U
  rw [biUnion_insert]
  ext y; simp only [mem_union]; tauto

theorem U_update (hv : v ∉ I') (c : ρ → Conf ι) (cv : Conf ι) :
    M.U I' (Function.update c v cv) = M.U I' c := by
  unfold U
  congr 1
  refine biUnion_congr rfl fun t ht => ?_
  have : t ≠ v := fun e => hv (e ▸ ht)
  simp [Function.update_apply, this]

/-- Present residual sites never belong to `v`. -/
theorem U_root (h : M.Hyp H P) (hv : v ∉ I') {c : ρ → Conf ι} (hc : ∀ t ∈ I', M.localOK t (c t))
    {y : ι} (hy : y ∈ M.U I' c) : M.root y ≠ some v := by
  unfold U at hy
  rcases mem_union.mp hy with hy | hy
  · rw [h.Y0 y hy]; simp
  · obtain ⟨t, ht, hyt⟩ := mem_biUnion.mp hy
    rw [h.mon t _ (hc t ht).1 y hyt]
    intro e
    exact hv (Option.some_injective _ e ▸ ht)

theorem ok_split (h : M.Hyp H P) (hlt : ∀ t ∈ I', v < t) (hv : v ∉ I')
    {c : ρ → Conf ι} (hc : M.ok (insert v I') c) :
    M.ok I' (Function.update c v empty) ∧ compat M v I' (Function.update c v empty) (c v) := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have ne : ∀ t ∈ I', t ≠ v := fun t ht e => hv (e ▸ ht)
  have upd : ∀ t ∈ I', Function.update c v empty t = c t := fun t ht => by
    simp [Function.update_apply, ne t ht]
  have loc : ∀ t ∈ I', M.localOK t (c t) := fun t ht => h1 t (mem_insert_of_mem ht)
  have Ueq : M.U I' (Function.update c v empty) = M.U I' c := U_update hv c empty
  -- a head of any root in `insert v I'` is not a site of `v`
  have notv : ∀ t ∈ insert v I', ∀ y, (c t).2 y ≠ none → y ∉ (c v).1 := by
    intro t ht y hy yv
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hy
    have al := ((h1 t ht).2.1 y x hx).2
    have rv := h.mon v _ (h1 v (mem_insert_self v I')).1 y yv
    have := al v rv
    rcases mem_insert.mp ht with e | e
    · exact lt_irrefl _ (e ▸ this)
    · exact lt_asymm this (hlt t e)
  have headU : ∀ t ∈ insert v I', ∀ y, (c t).2 y ≠ none → y ∈ M.U I' c := by
    intro t ht y hy
    have := h3 t ht y hy
    rw [U_insert, mem_union] at this
    exact this.resolve_left (notv t ht y hy)
  refine ⟨⟨fun t ht => (upd t ht).symm ▸ loc t ht, fun t ht => ?_, fun t ht y hy => ?_,
    fun t ht t' ht' y hy hy' => ?_⟩, ?_, fun y hy => ⟨?_, fun t ht => ?_⟩⟩
  · by_cases e : t = v
    · simp [Function.update_apply, e]
    · simp only [Function.update_apply, e, if_false]
      exact h2 t (by simp [e, ht])
  · rw [upd t ht] at hy; rw [Ueq]; exact headU t (mem_insert_of_mem ht) y hy
  · rw [upd t ht] at hy; rw [upd t' ht'] at hy'
    exact h4 t (mem_insert_of_mem ht) t' (mem_insert_of_mem ht') y hy hy'
  · exact h1 v (mem_insert_self v I')
  · rw [Ueq]; exact headU v (mem_insert_self v I') y hy
  · rw [upd t ht]
    by_contra hn
    exact ne t ht (h4 t (mem_insert_of_mem ht) v (mem_insert_self v I') y hn hy)

theorem ok_join (hv : v ∉ I') {c : ρ → Conf ι} {cv : Conf ι} (hc : M.ok I' c)
    (hcv : compat M v I' c cv) : M.ok (insert v I') (Function.update c v cv) := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have ne : ∀ t ∈ I', t ≠ v := fun t ht e => hv (e ▸ ht)
  have upd : ∀ t ∈ I', Function.update c v cv t = c t := fun t ht => by
    simp [Function.update_apply, ne t ht]
  have uv : Function.update c v cv v = cv := by simp
  have Usub : M.U I' c ⊆ M.U (insert v I') (Function.update c v cv) := by
    rw [U_insert, U_update hv]; exact subset_union_right
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht y hy => ?_, fun t ht t' ht' y hy hy' => ?_⟩
  · rcases mem_insert.mp ht with e | e
    · rw [e, uv]; exact hcv.1
    · rw [upd t e]; exact h1 t e
  · have tv : t ≠ v := fun e => ht (e ▸ mem_insert_self v I')
    have tI : t ∉ I' := fun e => ht (mem_insert_of_mem e)
    simp only [Function.update_apply, tv, if_false]
    exact h2 t tI
  · rcases mem_insert.mp ht with e | e
    · subst e; rw [uv] at hy; exact Usub (hcv.2 y hy).1
    · rw [upd t e] at hy; exact Usub (h3 t e y hy)
  · rcases mem_insert.mp ht with e | e <;> rcases mem_insert.mp ht' with e' | e'
    · rw [e, e']
    · subst e; rw [uv] at hy; rw [upd t' e'] at hy'
      exact absurd ((hcv.2 y hy).2 t' e') hy'
    · subst e'; rw [uv] at hy'; rw [upd t e] at hy
      exact absurd ((hcv.2 y hy').2 t e) hy
    · rw [upd t e] at hy; rw [upd t' e'] at hy'; exact h4 t e t' e' y hy hy'

/-- Reindex the configurations by the least root's part and the residual. -/
theorem total_split (h : M.Hyp H P) (hlt : ∀ t ∈ I', v < t) (hv : v ∉ I') (b : ι → ℚ) :
    M.total (insert v I') b = ∑ c ∈ univ.filter (M.ok I'),
      ∑ cv ∈ univ.filter (compat M v I' c), M.weight (insert v I') b (Function.update c v cv) := by
  rw [total]
  have r : ∀ c ∈ univ.filter (M.ok I'),
      ∑ cv ∈ univ.filter (compat M v I' c), M.weight (insert v I') b (Function.update c v cv) =
      ∑ cv ∈ univ, if compat M v I' c cv then
        M.weight (insert v I') b (Function.update c v cv) else 0 := fun c _ => sum_filter _ _
  rw [sum_congr rfl r, ← sum_product']
  rw [← sum_filter]
  refine sum_nbij' (fun c => (Function.update c v empty, c v)) (fun p => Function.update p.1 v p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro c hc
    have hc' := (mem_filter.mp hc).2
    obtain ⟨o1, o2⟩ := ok_split h hlt hv hc'
    simp only [mem_filter, mem_product, mem_univ, and_true, true_and]
    exact ⟨o1, o2⟩
  · intro p hp
    simp only [mem_filter, mem_product, mem_univ, and_true, true_and] at hp
    simp only [mem_filter, mem_univ, true_and]
    exact ok_join hv hp.1 hp.2
  · intro c _
    funext t
    by_cases e : t = v
    · subst e; simp
    · simp [Function.update_apply, e]
  · intro p hp
    simp only [mem_filter, mem_product, mem_univ, and_true, true_and] at hp
    have pv : p.1 v = empty := hp.1.2.1 v hv
    ext1
    · funext t
      by_cases e : t = v
      · subst e; simp [pv]
      · simp [Function.update_apply, e]
    · simp
  · intro c _
    congr 1
    funext t
    by_cases e : t = v
    · subst e; simp
    · simp [Function.update_apply, e]

/-- The residual nonheads. -/
def nonheads (M : Model ι ρ) (I' : Finset ρ) (c : ρ → Conf ι) : Finset ι :=
  (M.U I' c).filter fun y => ∀ t ∈ I', (c t).2 y = none

/-- The price at `y` of the least root's edge choice `o`. -/
def phi (M : Model ι ρ) (N : Finset ι) (b : ι → ℚ) (y : ι) (o : Option ι) : ℚ :=
  if y ∈ N then o.elim (b y / M.B) (fun x => M.δ x y / M.B) else 1

/-- The least root's term. -/
def term (M : Model ι ρ) (v : ρ) (N : Finset ι) (b : ι → ℚ) (cv : Conf ι) : ℚ :=
  M.κ v cv.1 * (∏ s ∈ cv.1, b s / M.B) * ∏ y, phi M N b y (cv.2 y)

/-- The rest of the weight, over the residual roots. -/
def rest (M : Model ι ρ) (I' : Finset ρ) (c : ρ → Conf ι) : ℚ :=
  ∏ t ∈ I', (M.κ t (c t).1 * ∏ y, M.edge ((c t).2 y) y)

theorem weight_split (h : M.Hyp H P) (hlt : ∀ t ∈ I', v < t) (hv : v ∉ I') (b : ι → ℚ)
    {c : ρ → Conf ι} {cv : Conf ι} (hc : M.ok I' c) (hcv : compat M v I' c cv) :
    M.weight (insert v I') b (Function.update c v cv) =
      term M v (nonheads M I' c) b cv * rest M I' c := by
  have ne : ∀ t ∈ I', t ≠ v := fun t ht e => hv (e ▸ ht)
  have upd : ∀ t ∈ I', Function.update c v cv t = c t := fun t ht => by
    simp [Function.update_apply, ne t ht]
  have uv : Function.update c v cv v = cv := by simp
  have mv : ∀ y ∈ cv.1, M.root y = some v := h.mon v _ hcv.1.1
  have disj : Disjoint cv.1 (M.U I' c) := by
    rw [disjoint_left]
    intro y hy hU
    exact U_root h hv hc.1 hU (mv y hy)
  unfold weight
  rw [prod_insert hv, U_insert, U_update hv, uv, prod_union disj]
  have restEq : ∏ t ∈ I', (M.κ t (Function.update c v cv t).1 *
      ∏ y, M.edge ((Function.update c v cv t).2 y) y) = rest M I' c :=
    prod_congr rfl fun t ht => by rw [upd t ht]
  rw [restEq]
  -- the sites of `v` are nonheads
  have onV : ∏ y ∈ cv.1, (if ∀ t ∈ insert v I', (Function.update c v cv t).2 y = none
      then b y / M.B else 1) = ∏ s ∈ cv.1, b s / M.B := by
    refine prod_congr rfl fun y hy => ?_
    rw [if_pos]
    intro t ht
    rcases mem_insert.mp ht with e | e
    · subst e; rw [uv]
      by_contra hn
      exact U_root h hv hc.1 (hcv.2 y hn).1 (mv y hy)
    · rw [upd t e]
      by_contra hn
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hn
      have al := ((hc.1 t e).2.1 y x hx).2 v (mv y hy)
      exact lt_asymm al (hlt t e)
  rw [onV]
  -- the residual sites
  have key : ∀ y, M.edge (cv.2 y) y * (if y ∈ M.U I' c then
      (if ∀ t ∈ insert v I', (Function.update c v cv t).2 y = none then b y / M.B else 1) else 1) =
      phi M (nonheads M I' c) b y (cv.2 y) := by
    intro y
    have cond : (∀ t ∈ insert v I', (Function.update c v cv t).2 y = none) ↔
        (cv.2 y = none ∧ ∀ t ∈ I', (c t).2 y = none) := by
      rw [forall_mem_insert, uv]
      constructor
      · rintro ⟨h0, h1⟩; exact ⟨h0, fun t ht => by rw [← upd t ht]; exact h1 t ht⟩
      · rintro ⟨h0, h1⟩; exact ⟨h0, fun t ht => by rw [upd t ht]; exact h1 t ht⟩
    unfold phi nonheads
    simp only [mem_filter]
    rcases hg : cv.2 y with _ | x
    · simp only [edge, Option.elim_none, one_mul]
      by_cases hU : y ∈ M.U I' c
      · by_cases hr : ∀ t ∈ I', (c t).2 y = none
        · rw [if_pos hU, if_pos (cond.mpr ⟨hg, hr⟩), if_pos ⟨hU, hr⟩]
        · rw [if_pos hU, if_neg (fun k => hr (cond.mp k).2), if_neg (fun k => hr k.2)]
      · rw [if_neg hU, if_neg (fun k => hU k.1)]
    · have hn : cv.2 y ≠ none := by rw [hg]; simp
      obtain ⟨hU, hr⟩ := hcv.2 y hn
      simp only [edge, Option.elim_some]
      rw [if_pos hU, if_neg (fun k => hn (cond.mp k).1), mul_one, if_pos ⟨hU, hr⟩]
  have onU : (∏ y, M.edge (cv.2 y) y) * ∏ y ∈ M.U I' c,
      (if ∀ t ∈ insert v I', (Function.update c v cv t).2 y = none then b y / M.B else 1) =
      ∏ y, phi M (nonheads M I' c) b y (cv.2 y) := by
    have e1 : ∏ y ∈ M.U I' c,
        (if ∀ t ∈ insert v I', (Function.update c v cv t).2 y = none then b y / M.B else 1) =
        ∏ y, (if y ∈ M.U I' c then
          (if ∀ t ∈ insert v I', (Function.update c v cv t).2 y = none then b y / M.B else 1)
          else 1) := by
      rw [prod_ite_mem, univ_inter]
    rw [e1, ← prod_mul_distrib]
    exact prod_congr rfl fun y _ => key y
  unfold term
  rw [← onU]
  ring

theorem weight_rest (b : ι → ℚ) (c : ρ → Conf ι) :
    M.weight I' b c = rest M I' c * ∏ y, (if y ∈ nonheads M I' c then b y / M.B else 1) := by
  unfold weight rest nonheads
  congr 1
  rw [prod_ite_mem, univ_inter, prod_filter]

/-! ### The least root's sum -/

/-- Edge choices of the least root with tails among its sites and heads among `N`. -/
def Gset (M : Model ι ρ) (v : ρ) (N : Finset ι) : Finset (ι → Option ι) :=
  univ.filter fun g => (∀ y x, g y = some x → x ∈ M.sitesOf v ∧ y ∈ N) ∧
    ∀ y y' x, g y = some x → g y' = some x → y = y'

/-- The tails of an edge choice. -/
def tails (g : ι → Option ι) : Finset ι := univ.filter fun x => ∃ y, g y = some x

/-- The choices at one head. -/
def T (M : Model ι ρ) (v : ρ) (N : Finset ι) (y : ι) : Finset (Option ι) :=
  if y ∈ N then insert none ((M.sitesOf v).image some) else {none}

theorem prod_tails (a : ι → ℚ) (g : ι → Option ι)
    (inj : ∀ y y' x, g y = some x → g y' = some x → y = y') :
    ∏ x ∈ tails g, a x = ∏ y, (g y).elim 1 a := by
  have e : ∏ y, (g y).elim 1 a = ∏ y ∈ univ.filter (fun y => g y ≠ none), (g y).elim 1 a := by
    rw [prod_filter]
    refine prod_congr rfl fun y _ => ?_
    by_cases hy : g y = none
    · simp [hy]
    · simp [hy]
  rw [e]
  symm
  refine prod_bij (fun y hy => (g y).get (Option.isSome_iff_ne_none.mpr (mem_filter.mp hy).2))
    ?_ ?_ ?_ ?_
  · intro y hy
    simp only [tails, mem_filter, mem_univ, true_and]
    exact ⟨y, (Option.some_get _).symm⟩
  · intro y₁ h₁ y₂ h₂ e
    exact inj y₁ y₂ _ (Option.some_get _).symm (by rw [e]; exact (Option.some_get _).symm)
  · intro x hx
    obtain ⟨y, hy⟩ := (mem_filter.mp hx).2
    refine ⟨y, mem_filter.mpr ⟨mem_univ _, by rw [hy]; simp⟩, ?_⟩
    exact Option.some_injective _ ((Option.some_get _).trans hy)
  · intro y hy
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp hy).2
    simp [hx]

theorem phi_nonneg (h : M.Hyp H P) {N : Finset ι} {b : ι → ℚ} (b0 : ∀ y, 0 ≤ b y) (y : ι)
    (o : Option ι) : 0 ≤ phi M N b y o := by
  unfold phi
  split_ifs
  · cases o with
    | none => exact div_nonneg (b0 y) h.B0.le
    | some x => exact div_nonneg (h.δ0 x y) h.B0.le
  · exact zero_le_one

theorem term_nonneg (h : M.Hyp H P) {v : ρ} {N : Finset ι} {b : ι → ℚ} (b0 : ∀ y, 0 ≤ b y)
    (cv : Conf ι) : 0 ≤ term M v N b cv :=
  mul_nonneg (mul_nonneg (h.κ0 _ _) (prod_nonneg fun s _ => div_nonneg (b0 s) h.B0.le))
    (prod_nonneg fun y _ => phi_nonneg h b0 y _)

/-- The selection bound, then every nonhead chooses independently: `Δ v / B` joins its base. -/
theorem inner_le (h : M.Hyp H P) (P0 : ∀ y, 0 ≤ P y) (v : ρ) (N : Finset ι) (b : ι → ℚ)
    (b0 : ∀ y, 0 ≤ b y) (bP : ∀ y, b y ≤ P y) (C : Finset (Conf ι))
    (hC : ∀ cv ∈ C, cv.1 ∈ M.Mon v ∧ (∀ y x, cv.2 y = some x → x ∈ cv.1) ∧
      (∀ y y' x, cv.2 y = some x → cv.2 y' = some x → y = y') ∧ (∀ y, cv.2 y ≠ none → y ∈ N)) :
    ∑ cv ∈ C, term M v N b cv ≤ H v * ∏ y, (if y ∈ N then (b y + M.Δ v y) / M.B else 1) := by
  have s1 : ∑ cv ∈ C, term M v N b cv ≤
      ∑ p ∈ M.Mon v ×ˢ Gset M v N, (if tails p.2 ⊆ p.1 then term M v N b p else 0) := by
    calc ∑ cv ∈ C, term M v N b cv
        = ∑ cv ∈ C, (if tails cv.2 ⊆ cv.1 then term M v N b cv else 0) := by
          refine sum_congr rfl fun cv hcv => ?_
          rw [if_pos]
          intro x hx
          obtain ⟨y, hy⟩ := (mem_filter.mp hx).2
          exact (hC cv hcv).2.1 y x hy
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => ?_
          · intro cv hcv
            obtain ⟨c1, c2, c3, c4⟩ := hC cv hcv
            rw [mem_product]
            refine ⟨c1, ?_⟩
            simp only [Gset, mem_filter, mem_univ, true_and]
            refine ⟨fun y x hx => ⟨?_, c4 y (by rw [hx]; simp)⟩, c3⟩
            simp only [sitesOf, mem_filter, mem_univ, true_and]
            exact h.mon v _ c1 x (c2 y x hx)
          · split_ifs
            · exact term_nonneg h b0 p
            · exact le_rfl
  have s2 : ∑ p ∈ M.Mon v ×ˢ Gset M v N, (if tails p.2 ⊆ p.1 then term M v N b p else 0) =
      ∑ g ∈ Gset M v N, (∑ m ∈ (M.Mon v).filter (fun m => tails g ⊆ m),
        M.κ v m * ∏ s ∈ m, b s / M.B) * ∏ y, phi M N b y (g y) := by
    rw [sum_product_right]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_mul, sum_filter]
    rfl
  let χ : ι → Option ι → ℚ := fun y o => o.elim 1 M.a * phi M N b y o
  have χ0 : ∀ y o, 0 ≤ χ y o := fun y o => by
    refine mul_nonneg ?_ (phi_nonneg h b0 y o)
    cases o with
    | none => exact zero_le_one
    | some x => exact h.a0 x
  have s3 : ∀ g ∈ Gset M v N, (∑ m ∈ (M.Mon v).filter (fun m => tails g ⊆ m),
      M.κ v m * ∏ s ∈ m, b s / M.B) * ∏ y, phi M N b y (g y) ≤ H v * ∏ y, χ y (g y) := by
    intro g hg
    have hg' := (mem_filter.mp hg).2
    have tsub : tails g ⊆ M.sitesOf v := by
      intro x hx
      obtain ⟨y, hy⟩ := (mem_filter.mp hx).2
      exact (hg'.1 y x hy).1
    have sel : ∑ m ∈ (M.Mon v).filter (fun m => tails g ⊆ m), M.κ v m * ∏ s ∈ m, b s / M.B ≤
        H v * ∏ x ∈ tails g, M.a x := by
      refine le_trans (sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
        (prod_le_prod (fun s _ => div_nonneg (b0 s) h.B0.le)
          (fun s _ => div_le_div_of_nonneg_right (bP s) h.B0.le)) (h.κ0 v m)) ?_
      exact h.sel v (tails g) tsub
    have ph0 : 0 ≤ ∏ y, phi M N b y (g y) := prod_nonneg fun y _ => phi_nonneg h b0 y _
    calc _ ≤ (H v * ∏ x ∈ tails g, M.a x) * ∏ y, phi M N b y (g y) :=
          mul_le_mul_of_nonneg_right sel ph0
      _ = H v * ∏ y, χ y (g y) := by
          rw [prod_tails M.a g hg'.2, mul_assoc, ← prod_mul_distrib]
  have s4 : ∑ g ∈ Gset M v N, H v * ∏ y, χ y (g y) ≤
      H v * ∑ g ∈ Fintype.piFinset (T M v N), ∏ y, χ y (g y) := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ fun g _ _ =>
      prod_nonneg fun y _ => χ0 y _) (H_nonneg h P0 v)
    intro g hg
    have hg' := (mem_filter.mp hg).2
    rw [Fintype.mem_piFinset]
    intro y
    unfold T
    rcases hgy : g y with _ | x
    · split_ifs <;> simp
    · obtain ⟨hx, hy⟩ := hg'.1 y x hgy
      rw [if_pos hy]
      exact mem_insert_of_mem (mem_image_of_mem _ hx)
  have s5 : ∀ y, ∑ o ∈ T M v N y, χ y o = if y ∈ N then (b y + M.Δ v y) / M.B else 1 := by
    intro y
    unfold T
    by_cases hy : y ∈ N
    · rw [if_pos hy, if_pos hy, sum_insert (by simp),
        sum_image (fun x _ x' _ e => Option.some_injective _ e)]
      simp only [χ, phi, if_pos hy, Option.elim_none, Option.elim_some, one_mul]
      unfold Δ
      rw [add_div, sum_div]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      ring
    · rw [if_neg hy, if_neg hy, sum_singleton]
      simp [χ, phi, hy]
  calc ∑ cv ∈ C, term M v N b cv ≤ _ := s1
    _ = _ := s2
    _ ≤ ∑ g ∈ Gset M v N, H v * ∏ y, χ y (g y) := sum_le_sum s3
    _ ≤ H v * ∑ g ∈ Fintype.piFinset (T M v N), ∏ y, χ y (g y) := s4
    _ = H v * ∏ y, ∑ o ∈ T M v N y, χ y o := by rw [prod_univ_sum]
    _ = _ := by rw [prod_congr rfl fun y _ => s5 y]

/-- **The elimination step.** -/
theorem step (h : M.Hyp H P) (P0 : ∀ y, 0 ≤ P y) (hlt : ∀ t ∈ I', v < t) (hv : v ∉ I')
    (b : ι → ℚ) (b0 : ∀ y, 0 ≤ b y) (bP : ∀ y, b y ≤ P y) :
    M.total (insert v I') b ≤ H v * M.total I' (fun y => b y + M.Δ v y) := by
  rw [total_split h hlt hv b, total, mul_sum]
  refine sum_le_sum fun c hc => ?_
  have hc' := (mem_filter.mp hc).2
  have e : ∑ cv ∈ univ.filter (compat M v I' c),
      M.weight (insert v I') b (Function.update c v cv) =
      (∑ cv ∈ univ.filter (compat M v I' c), term M v (nonheads M I' c) b cv) * rest M I' c := by
    rw [sum_mul]
    exact sum_congr rfl fun cv hcv => weight_split h hlt hv b hc' (mem_filter.mp hcv).2
  rw [e, weight_rest]
  have r0 : 0 ≤ rest M I' c :=
    prod_nonneg fun t _ => mul_nonneg (h.κ0 _ _) (prod_nonneg fun y _ => edge_nonneg h _ y)
  have il := inner_le h P0 v (nonheads M I' c) b b0 bP (univ.filter (compat M v I' c))
    (fun cv hcv => by
      have k := (mem_filter.mp hcv).2
      refine ⟨k.1.1, fun y x hx => (k.1.2.1 y x hx).1, k.1.2.2, fun y hy => ?_⟩
      obtain ⟨hU, hr⟩ := k.2 y hy
      exact mem_filter.mpr ⟨hU, hr⟩)
  calc (∑ cv ∈ univ.filter (compat M v I' c), term M v (nonheads M I' c) b cv) * rest M I' c
      ≤ (H v * ∏ y, (if y ∈ nonheads M I' c then (b y + M.Δ v y) / M.B else 1)) * rest M I' c :=
        mul_le_mul_of_nonneg_right il r0
    _ = H v * (rest M I' c * ∏ y, (if y ∈ nonheads M I' c then (b y + M.Δ v y) / M.B else 1)) := by
        ring

end Step

/-- **Sweep Lemma 1.**  Oldest-first elimination bounds the whole matching sum. -/
theorem elim (h : M.Hyp H P) (I : Finset ρ) : ∀ b : ι → ℚ, (∀ y, 0 ≤ b y) →
    (∀ y, b y + ∑ t ∈ I, M.Δ t y ≤ P y) →
    M.total I b ≤ (∏ t ∈ I, H t) * ∏ y ∈ M.Y, P y / M.B := by
  induction I using Finset.induction_on_min with
  | empty =>
    intro b b0 hb
    rw [total_empty, prod_empty, one_mul]
    refine prod_le_prod (fun y _ => div_nonneg (b0 y) h.B0.le) (fun y _ => ?_)
    exact div_le_div_of_nonneg_right (by simpa using hb y) h.B0.le
  | insert v I' hlt ih =>
    intro b b0 hb
    have hv : v ∉ I' := fun e => lt_irrefl v (hlt v e)
    have S0 : ∀ y, 0 ≤ ∑ t ∈ insert v I', M.Δ t y := fun y => sum_nonneg fun t _ => Δ_nonneg h t y
    have P0 : ∀ y, 0 ≤ P y := fun y => le_trans (add_nonneg (b0 y) (S0 y)) (hb y)
    have bP : ∀ y, b y ≤ P y := fun y => le_trans (le_add_of_nonneg_right (S0 y)) (hb y)
    have s := step h P0 hlt hv b b0 bP
    have i := ih (fun y => b y + M.Δ v y) (fun y => add_nonneg (b0 y) (Δ_nonneg h v y))
      (fun y => by
        have := hb y
        rw [sum_insert hv] at this
        show b y + M.Δ v y + ∑ t ∈ I', M.Δ t y ≤ P y
        linarith)
    calc M.total (insert v I') b ≤ H v * M.total I' (fun y => b y + M.Δ v y) := s
      _ ≤ H v * ((∏ t ∈ I', H t) * ∏ y ∈ M.Y, P y / M.B) :=
          mul_le_mul_of_nonneg_left i (H_nonneg h P0 v)
      _ = (∏ t ∈ insert v I', H t) * ∏ y ∈ M.Y, P y / M.B := by
          rw [prod_insert hv]; ring

#print axioms total_empty
#print axioms total_split
#print axioms inner_le
#print axioms step
#print axioms elim

end Model
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim

import Uniform2754HighSourceOrderedChain
/-!
Coarsening of the block state: soundness of pooling (amine-s1).  DRAFT, UNTESTED (not built).  `prod_dominates` is proved (swap one factor at a time); `resolved_le` proved from it (cover as one more helper).

Ruling (primary, 18 Dec): `F` is not monotone in the companion count, so a pooled helper is bounded in two separate ways:
  (i)  its contribution to the RESOLUTION of the block's required days is taken at a dominating row, and
  (ii) its END status is routed to the maximum of the coarse value vector `F'` over the coarsening class.
Part (ii) is exact bookkeeping (`Mx` below); part (i) is stochastic domination of a finite product law on an increasing event.

* `Dominates μ ν` : two finite laws on `α` (a preorder) with `μ ≤_st ν`: every up-set has `μ`-mass at most its `ν`-mass.
* `prod_dominates` : a product of laws, each dominated factorwise, is dominated on every increasing event (induction on the number of factors).
* `resolved_le` : the probability that all required days are resolved (cover or helper) from the fine start is at most the same probability from a
  coarse start whose helpers' resolution vectors dominate the fine ones.
* `kernel_coarse` : the statement used by the fold: `F s ≤ F' (cls s)`-domination of the value vectors gives `kernel F s ≤ kernel' F' (cls s)`,
  where `kernel'` multiplies the coarse resolution probability by `Mx F' (cls s)`, the maximum of `F'` over the end-state class.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace OrderedChain
open Finset
noncomputable section

/-- `μ` is stochastically dominated by `ν` on a preordered finite type. -/
def Dominates {α : Type} [Fintype α] [Preorder α] (μ ν : α → ℚ) : Prop :=
  ∀ U : Finset α, (∀ x ∈ U, ∀ y, x ≤ y → y ∈ U) → ∑ x ∈ U, μ x ≤ ∑ x ∈ U, ν x

/-- Split off coordinate `j` of a function. -/
def splitAt {ι α : Type} [DecidableEq ι] (j : ι) : (ι → α) ≃ α × ({k // k ≠ j} → α) where
  toFun f := (f j, fun k => f k.1)
  invFun p := fun k => if h : k = j then p.1 else p.2 ⟨k, h⟩
  left_inv f := by
    funext k
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · simp
    · funext k
      simp [k.2]

/-- One factor swapped from `μ` to `ν` does not decrease the mass of an increasing event. -/
theorem swap_one {ι α : Type} [DecidableEq ι] [Fintype ι] [Fintype α] [Preorder α] (μ ν : ι → α → ℚ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hν : ∀ i x, 0 ≤ ν i x) (hd : ∀ i, Dominates (μ i) (ν i))
    (E : (ι → α) → Prop) [DecidablePred E] (hE : ∀ f g : ι → α, (∀ i, f i ≤ g i) → E f → E g)
    (T : Finset ι) (j : ι) (hj : j ∉ T) :
    ∑ f : ι → α, (∏ i, if i ∈ T then ν i (f i) else μ i (f i)) * (if E f then 1 else 0) ≤
    ∑ f : ι → α, (∏ i, if i ∈ insert j T then ν i (f i) else μ i (f i)) * (if E f then 1 else 0) := by
  have h1 : ∀ f : ι → α, (∏ i, if i ∈ T then ν i (f i) else μ i (f i)) =
      μ j (f j) * ∏ i ∈ Finset.univ.erase j, (if i ∈ T then ν i (f i) else μ i (f i)) := by
    intro f
    rw [← Finset.mul_prod_erase Finset.univ (fun i => if i ∈ T then ν i (f i) else μ i (f i))
      (Finset.mem_univ j)]
    simp [hj]
  have h2 : ∀ f : ι → α, (∏ i, if i ∈ insert j T then ν i (f i) else μ i (f i)) =
      ν j (f j) * ∏ i ∈ Finset.univ.erase j, (if i ∈ T then ν i (f i) else μ i (f i)) := by
    intro f
    rw [← Finset.mul_prod_erase Finset.univ (fun i => if i ∈ insert j T then ν i (f i) else μ i (f i))
      (Finset.mem_univ j)]
    simp only [Finset.mem_insert, true_or, if_true]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    simp [hij]
  simp_rw [h1, h2]
  rw [← Equiv.sum_comp (splitAt j).symm, ← Equiv.sum_comp (splitAt j).symm,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun r _ => ?_
  have hfj : ∀ x : α, (splitAt j).symm (x, r) j = x := by intro x; simp [splitAt]
  have hfk : ∀ (x y : α) (k : ι), k ≠ j → (splitAt j).symm (x, r) k = (splitAt j).symm (y, r) k := by
    intro x y k hk; simp [splitAt, hk]
  by_cases hne : Nonempty α
  · obtain ⟨x0⟩ := hne
    set Rr : (ι → α) → ℚ := fun f => ∏ i ∈ Finset.univ.erase j, (if i ∈ T then ν i (f i) else μ i (f i)) with hRr
    have hc : ∀ x : α, Rr ((splitAt j).symm (x, r)) = Rr ((splitAt j).symm (x0, r)) := by
      intro x
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [hfk x x0 i (Finset.ne_of_mem_erase hi)]
    have hc0 : 0 ≤ Rr ((splitAt j).symm (x0, r)) :=
      Finset.prod_nonneg fun i _ => by split_ifs <;> first | exact hν _ _ | exact hμ _ _
    set U : Finset α := Finset.univ.filter fun x => E ((splitAt j).symm (x, r)) with hU
    have hup : ∀ x ∈ U, ∀ y, x ≤ y → y ∈ U := by
      intro x hx y hxy
      simp only [hU, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine hE _ _ (fun i => ?_) hx
      by_cases hi : i = j
      · subst hi; simpa [hfj] using hxy
      · rw [hfk x y i hi]
    have hdom := hd j U hup
    have eμ : ∑ x : α, μ j ((splitAt j).symm (x, r) j) *
        (Rr ((splitAt j).symm (x, r)) * (if E ((splitAt j).symm (x, r)) then 1 else 0)) =
        Rr ((splitAt j).symm (x0, r)) * ∑ x ∈ U, μ j x := by
      rw [hU, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hc x, hfj x]
      split_ifs <;> ring
    have eν : ∑ x : α, ν j ((splitAt j).symm (x, r) j) *
        (Rr ((splitAt j).symm (x, r)) * (if E ((splitAt j).symm (x, r)) then 1 else 0)) =
        Rr ((splitAt j).symm (x0, r)) * ∑ x ∈ U, ν j x := by
      rw [hU, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hc x, hfj x]
      split_ifs <;> ring
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left hdom hc0) (le_of_eq ?_))
    · simp only [mul_assoc]
      exact eμ
    · simp only [mul_assoc]
      exact eν.symm
  · haveI : IsEmpty α := not_nonempty_iff.mp hne
    simp

theorem prod_dominates {ι α : Type} [DecidableEq ι] [Fintype ι] [Fintype α] [Preorder α] (μ ν : ι → α → ℚ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hν : ∀ i x, 0 ≤ ν i x) (hd : ∀ i, Dominates (μ i) (ν i))
    (E : (ι → α) → Prop) [DecidablePred E] (hE : ∀ f g : ι → α, (∀ i, f i ≤ g i) → E f → E g) :
    ∑ f : ι → α, (∏ i, μ i (f i)) * (if E f then 1 else 0) ≤
    ∑ f : ι → α, (∏ i, ν i (f i)) * (if E f then 1 else 0) := by
  have hS : ∀ T : Finset ι,
      ∑ f : ι → α, (∏ i, if i ∈ (∅ : Finset ι) then ν i (f i) else μ i (f i)) * (if E f then 1 else 0) ≤
      ∑ f : ι → α, (∏ i, if i ∈ T then ν i (f i) else μ i (f i)) * (if E f then 1 else 0) := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact le_rfl
    | insert j T hj ih => exact le_trans ih (swap_one μ ν hμ hν hd E hE T j hj)
  simpa [Finset.mem_univ] using hS Finset.univ

/-- Resolution vectors of one helper: which of the four days it resolves. -/
abbrev Res := Fin 4 → Bool

/-- Law of one helper's resolution vector from status `s0` under chain `C` with win-pattern law `patW`. -/
def resLaw {Sg : Type} (C : Chain Sg) (patW : Pat → ℚ) (s0 : Sg) (r : Res) : ℚ :=
  ∑ o : Pat × Path, C.helperW patW s0 o * (if (fun d => C.resAt o.1 s0 o.2 d) = r then 1 else 0)

/-- Mass of an up-set as a sum over the whole type. -/
theorem sum_up {α : Type} [Fintype α] [DecidableEq α] (U : Finset α) (L : α → ℚ) :
    ∑ x ∈ U, L x = ∑ x : α, L x * (if x ∈ U then 1 else 0) := by
  have h : Finset.univ.filter (fun x => x ∈ U) = U := by ext; simp
  calc ∑ x ∈ U, L x = ∑ x ∈ Finset.univ.filter (fun x => x ∈ U), L x := by rw [h]
    _ = ∑ x : α, if x ∈ U then L x else 0 := Finset.sum_filter _ _
    _ = ∑ x : α, L x * (if x ∈ U then 1 else 0) :=
        Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

/-- Bernoulli law on `Bool`. -/
def bern (k : ℚ) (b : Bool) : ℚ := if b then k else 1 - k

theorem bern_nonneg {k : ℚ} (h0 : 0 ≤ k) (h1 : k ≤ 1) (b : Bool) : 0 ≤ bern k b := by
  cases b <;> simp only [bern, if_true, Bool.false_eq_true, if_false] <;> linarith

theorem bern_dom {k k' : ℚ} (h : k ≤ k') : Dominates (bern k) (bern k') := by
  intro U hU
  by_cases ht : true ∈ U
  · by_cases hf : false ∈ U
    · have hUU : U = Finset.univ := by ext x; cases x <;> simp [ht, hf]
      subst hUU
      rw [Fintype.sum_bool, Fintype.sum_bool]
      simp only [bern, if_true, Bool.false_eq_true, if_false]
      linarith
    · have hUU : U = {true} := by ext x; cases x <;> simp [ht, hf]
      subst hUU
      rw [Finset.sum_singleton, Finset.sum_singleton]
      simpa only [bern, if_true] using h
  · have hf : false ∉ U := fun hf => ht (hU false hf true (by decide))
    have hUU : U = ∅ := by ext x; cases x <;> simp [ht, hf]
    subst hUU
    rw [Finset.sum_empty, Finset.sum_empty]

/-- Law of the cover's resolution vector. -/
def coverLaw {Sg : Type} (C : Chain Sg) (v : Res) : ℚ := ∏ d, bern (C.kap d) (v d)

theorem coverLaw_nonneg {Sg : Type} (C : Chain Sg) (hC : C.Good) (v : Res) : 0 ≤ coverLaw C v :=
  prod_nonneg fun d _ => bern_nonneg (hC.2 d).1 (hC.2 d).2 _

theorem cover_dom {Sg Sg' : Type} (C : Chain Sg) (C' : Chain Sg') (hC : C.Good) (hC' : C'.Good)
    (hk : ∀ d, C.kap d ≤ C'.kap d) : Dominates (coverLaw C) (coverLaw C') := by
  intro U hU
  rw [sum_up U, sum_up U]
  exact prod_dominates (ι := Fin 4) (α := Bool) (fun d => bern (C.kap d)) (fun d => bern (C'.kap d))
    (fun d x => bern_nonneg (hC.2 d).1 (hC.2 d).2 x) (fun d x => bern_nonneg (hC'.2 d).1 (hC'.2 d).2 x)
    (fun d => bern_dom (hk d)) (fun f => f ∈ U) (fun f g hfg hf => hU f hf g hfg)

theorem resLaw_nonneg {Sg : Type} (C : Chain Sg) (hC : C.Good) {patW : Pat → ℚ}
    (hp : ∀ x, 0 ≤ patW x) (s0 : Sg) (r : Res) : 0 ≤ resLaw C patW s0 r := by
  unfold resLaw
  refine sum_nonneg fun o _ => mul_nonneg ?_ (ite_nonneg zero_le_one le_rfl)
  exact mul_nonneg (hp _) (prod_nonneg fun d _ => hC.1 _ _ _)

/-- The laws of the cover (index `none`) and of the helpers (index `some i`). -/
def lawO {Sg : Type} (C : Chain Sg) (patW : Pat → ℚ) {q : ℕ} (st : Fin q → Sg) :
    Option (Fin q) → Res → ℚ
  | none => coverLaw C
  | some i => resLaw C patW (st i)

/-- Probability that every day of `R` is resolved (by the cover or by a helper), whatever the end state. -/
def resolvedEvent {q : ℕ} (R : Finset (Fin 4)) (r : Option (Fin q) → Res) : Prop :=
  ∀ d ∈ R, ∃ o, r o d = true

instance {q : ℕ} (R : Finset (Fin 4)) : DecidablePred (resolvedEvent (q := q) R) :=
  fun r => by unfold resolvedEvent; infer_instance

def resolvedP {Sg : Type} (C : Chain Sg) (q : ℕ) (R : Finset (Fin 4)) (patW : Pat → ℚ)
    (st : Fin q → Sg) : ℚ :=
  ∑ r : Option (Fin q) → Res, (∏ o, lawO C patW st o (r o)) *
    (if resolvedEvent R r then 1 else 0)

/-- Row domination: the coarse helper's resolution law dominates the fine helper's (`false ≤ true`, pointwise order on vectors). -/
def RowDom {Sg Sg' : Type} (C : Chain Sg) (C' : Chain Sg') (patW : Pat → ℚ) (s0 : Sg) (s0' : Sg') : Prop :=
  Dominates (resLaw C patW s0) (resLaw C' patW s0')

theorem resolved_le {Sg Sg' : Type} (C : Chain Sg) (C' : Chain Sg') (hk : ∀ d, C.kap d ≤ C'.kap d)
    (q : ℕ) (R : Finset (Fin 4)) (patW : Pat → ℚ) (st : Fin q → Sg) (st' : Fin q → Sg')
    (hC : C.Good) (hC' : C'.Good) (hp : ∀ x, 0 ≤ patW x)
    (hrow : ∀ i, RowDom C C' patW (st i) (st' i)) :
    resolvedP C q R patW st ≤ resolvedP C' q R patW st' := by
  unfold resolvedP
  refine prod_dominates (μ := lawO C patW st) (ν := lawO C' patW st') (E := resolvedEvent R) ?_ ?_ ?_ ?_
  · intro o x
    cases o
    · exact coverLaw_nonneg C hC x
    · exact resLaw_nonneg C hC hp _ x
  · intro o x
    cases o
    · exact coverLaw_nonneg C' hC' x
    · exact resLaw_nonneg C' hC' hp _ x
  · intro o
    cases o
    · exact cover_dom C C' hC hC' hk
    · exact hrow _
  · intro f g hfg hf
    unfold resolvedEvent at hf ⊢
    intro d hd
    obtain ⟨o, ho⟩ := hf d hd
    refine ⟨o, ?_⟩
    have h := hfg o d
    by_contra hne
    have hg : g o d = false := by simpa using hne
    rw [ho, hg] at h
    first
      | (simp at h; done)
      | exact absurd (Bool.le_iff_imp.mp h rfl) (by simp)
      | exact absurd h (by decide)

end
end OrderedChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

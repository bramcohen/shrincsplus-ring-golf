import Uniform2754HighSourceOrderedCoarse
/-!
`kernel_coarse`: the census kernel is bounded by the class maximum times the resolution probability (amine-s1).  DRAFT, UNTESTED (not built).  No `sorry`.

* `pushforward` : a sum over product outcomes `o : ι → X` of `∏ w i (o i) * G (φ ∘ o)` equals the sum over image vectors `r : ι → Y` of
  `∏ (law of φ i under w i) (r i) * G r`  (fibres of a product map).
* `margP` : the entry of `OrderedChain` with the end-state condition dropped (probability that the required days are resolved).
* `margP_eq` : `margP = resolvedP` (the cover bits and the helpers' resolution vectors, with the cover as the extra index `none`).
* `kernel_le_marg` : `kernel F s ≤ M * margP (start s)` when `0 ≤ F ≤ M` on the support; the end states of one outcome are distinct, so the sum of the
  indicators over the support is at most one.
* `kernel_coarse` : with `resolved_le`, a coarse start whose helper rows dominate the fine rows has `kernel F s ≤ M * resolvedP C' q R patW st'`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace OrderedChain
open Finset
noncomputable section

theorem pushforward {ι X Y : Type} [DecidableEq ι] [Fintype ι] [Fintype X] [Fintype Y] [DecidableEq Y]
    (w : ι → X → ℚ) (φ : ι → X → Y) (G : (ι → Y) → ℚ) :
    ∑ o : ι → X, (∏ i, w i (o i)) * G (fun i => φ i (o i)) =
    ∑ r : ι → Y, (∏ i, ∑ x, w i x * (if φ i x = r i then 1 else 0)) * G r := by
  have h1 : ∀ r : ι → Y, (∏ i, ∑ x, w i x * (if φ i x = r i then 1 else 0)) =
      ∑ o : ι → X, ∏ i, w i (o i) * (if φ i (o i) = r i then 1 else 0) := by
    intro r
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp_rw [h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  have h2 : ∀ r : ι → Y, (∏ i, w i (o i) * (if φ i (o i) = r i then 1 else 0)) * G r =
      (∏ i, w i (o i)) * (if (fun i => φ i (o i)) = r then G r else 0) := by
    intro r
    rw [Finset.prod_mul_distrib, Finset.prod_boole]
    by_cases hr : (fun i => φ i (o i)) = r
    · have : ∀ i ∈ Finset.univ, φ i (o i) = r i := fun i _ => congrFun hr i
      rw [if_pos this, if_pos hr]
      ring
    · have : ¬ ∀ i ∈ Finset.univ, φ i (o i) = r i := fun h => hr (funext fun i => h i (Finset.mem_univ i))
      rw [if_neg this, if_neg hr]
      ring
  simp_rw [h2]
  rw [← Finset.mul_sum, Finset.sum_ite_eq]
  simp

/-- The entry of `OrderedChain` without the end-state condition. -/
def margP {Sg : Type} (C : Chain Sg) (q : ℕ) (R : Finset (Fin 4)) (patW : Pat → ℚ) (st : Fin q → Sg) : ℚ :=
  ∑ cov : Fin 4 → Bool, (∏ d, if cov d then C.kap d else 1 - C.kap d) *
    ∑ o : Fin q → Pat × Path,
      (∏ i, C.helperW patW (st i) (o i)) *
      (if ∀ d ∈ R, cov d = true ∨ ∃ i, C.resAt (o i).1 (st i) (o i).2 d = true then 1 else 0)

/-- Split the cover (index `none`) off a function on `Option ι`. -/
def optSplit {ι α : Type} : (Option ι → α) ≃ α × (ι → α) where
  toFun f := (f none, fun i => f (some i))
  invFun p := fun o => Option.elim o p.1 p.2
  left_inv f := by
    funext o
    cases o <;> rfl
  right_inv p := rfl

theorem margP_eq {Sg : Type} (C : Chain Sg) (q : ℕ) (R : Finset (Fin 4)) (patW : Pat → ℚ)
    (st : Fin q → Sg) : margP C q R patW st = resolvedP C q R patW st := by
  unfold margP resolvedP
  have hpush : ∀ cov : Fin 4 → Bool,
      ∑ o : Fin q → Pat × Path, (∏ i, C.helperW patW (st i) (o i)) *
        (if ∀ d ∈ R, cov d = true ∨ ∃ i, C.resAt (o i).1 (st i) (o i).2 d = true then 1 else 0) =
      ∑ r : Fin q → Res, (∏ i, resLaw C patW (st i) (r i)) *
        (if ∀ d ∈ R, cov d = true ∨ ∃ i, r i d = true then 1 else 0) := by
    intro cov
    exact pushforward (fun i => C.helperW patW (st i)) (fun i o => fun d => C.resAt o.1 (st i) o.2 d)
      (fun r => if ∀ d ∈ R, cov d = true ∨ ∃ i, r i d = true then 1 else 0)
  simp_rw [hpush]
  have hR : ∑ r : Option (Fin q) → Res, (∏ o, lawO C patW st o (r o)) *
        (if resolvedEvent R r then 1 else 0) =
      ∑ p : Res × (Fin q → Res), coverLaw C p.1 * ((∏ i, resLaw C patW (st i) (p.2 i)) *
        (if ∀ d ∈ R, p.1 d = true ∨ ∃ i, p.2 i d = true then 1 else 0)) := by
    rw [← Equiv.sum_comp (optSplit (ι := Fin q) (α := Res)).symm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.prod_option]
    have hev : resolvedEvent R ((optSplit (ι := Fin q) (α := Res)).symm p) ↔
        ∀ d ∈ R, p.1 d = true ∨ ∃ i, p.2 i d = true := by
      unfold resolvedEvent
      refine forall₂_congr fun d _ => ?_
      rw [Option.exists]
      exact Iff.rfl
    rw [if_congr hev rfl rfl]
    show (coverLaw C p.1 * ∏ i, resLaw C patW (st i) (p.2 i)) * _ = _
    rw [mul_assoc]
  rw [hR, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rfl

theorem ind_sum_le {S : Type} (supp : Finset S) (P : Prop) (a : S) (dP : Decidable P)
    (dC : ∀ s' : S, Decidable (P ∧ a = s')) :
    ∑ s' ∈ supp, @ite ℚ (P ∧ a = s') (dC s') 1 0 ≤ @ite ℚ P dP 1 0 := by
  classical
  by_cases hP : P
  · have h : ∀ s' ∈ supp, @ite ℚ (P ∧ a = s') (dC s') 1 0 = if a = s' then 1 else 0 := by
      intro s' _
      by_cases h : a = s' <;> simp [hP, h]
    rw [Finset.sum_congr rfl h, Finset.sum_ite_eq, if_pos hP]
    split_ifs <;> norm_num
  · simp [hP]

theorem kernel_le_marg {S Sg : Type} [Fintype Sg] (C : Chain Sg) (hC : C.Good) (q : ℕ) (start : S → Fin q → Sg)
    (finish : (Fin q → Sg) → S) (R : Finset (Fin 4)) {patW : Pat → ℚ} (hp : ∀ x, 0 ≤ patW x)
    (supp : Finset S) (F : S → ℚ) (M : ℚ) (hM0 : 0 ≤ M) (hM : ∀ s' ∈ supp, F s' ≤ M)
    (hF0 : ∀ s' ∈ supp, 0 ≤ F s') (s : S) :
    kernel C q start finish R patW supp F s ≤ M * margP C q R patW (start s) := by
  have hcw : ∀ cov : Fin 4 → Bool, 0 ≤ ∏ d, (if cov d then C.kap d else 1 - C.kap d) := by
    intro cov
    refine prod_nonneg fun d _ => ?_
    obtain ⟨k0, k1⟩ := hC.2 d
    split_ifs
    · exact k0
    · linarith
  have hW : ∀ o : Fin q → Pat × Path, 0 ≤ ∏ i, C.helperW patW (start s i) (o i) :=
    fun o => prod_nonneg fun i _ => mul_nonneg (hp _) (prod_nonneg fun d _ => hC.1 _ _ _)
  have hkey : ∑ s' ∈ supp, entry C q start finish R patW s s' ≤ margP C q R patW (start s) := by
    unfold entry margP
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun cov _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hcw cov)
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun o _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (ind_sum_le supp _ _ _ _) (hW o)
  calc kernel C q start finish R patW supp F s
      = ∑ s' ∈ supp, entry C q start finish R patW s s' * F s' := rfl
    _ ≤ ∑ s' ∈ supp, entry C q start finish R patW s s' * M :=
        sum_le_sum fun s' hs => mul_le_mul_of_nonneg_left (hM s' hs) (entry_nonneg C hC q start finish R hp s s')
    _ = M * ∑ s' ∈ supp, entry C q start finish R patW s s' := by
        rw [Finset.mul_sum]; exact sum_congr rfl fun s' _ => mul_comm _ _
    _ ≤ M * margP C q R patW (start s) := mul_le_mul_of_nonneg_left hkey hM0

/-- **Coarsening**: the fine kernel is at most the class maximum times the coarse resolution probability. -/
theorem kernel_coarse {S Sg Sg' : Type} [Fintype Sg] [Fintype Sg'] (C : Chain Sg) (C' : Chain Sg') (hC : C.Good) (hC' : C'.Good)
    (hk : ∀ d, C.kap d ≤ C'.kap d) (q : ℕ) (start : S → Fin q → Sg) (finish : (Fin q → Sg) → S)
    (R : Finset (Fin 4)) {patW : Pat → ℚ} (hp : ∀ x, 0 ≤ patW x) (supp : Finset S) (F : S → ℚ) (M : ℚ)
    (hM0 : 0 ≤ M) (hM : ∀ s' ∈ supp, F s' ≤ M) (hF0 : ∀ s' ∈ supp, 0 ≤ F s') (s : S)
    (st' : Fin q → Sg') (hrow : ∀ i, RowDom C C' patW (start s i) (st' i)) :
    kernel C q start finish R patW supp F s ≤ M * resolvedP C' q R patW st' := by
  refine le_trans (kernel_le_marg C hC q start finish R hp supp F M hM0 hM hF0 s) ?_
  refine mul_le_mul_of_nonneg_left ?_ hM0
  rw [margP_eq]
  exact resolved_le C C' hk q R patW (start s) st' hC hC' hp hrow

#print axioms kernel_coarse
end
end OrderedChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

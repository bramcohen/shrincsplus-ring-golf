import Uniform2752InteriorFoldRootElim

/-! The first root is priced by its chosen destinations. Keep the
ordered marker prices inside the sum for each head set. The ordinary
tail-factor estimate is not used at this root. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
  {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ} {I : Finset ρ}

def heads (N : Finset ι) (cv : Conf ι) := N.filter fun y => cv.2 y ≠ none

def headTerm (M : Model ι ρ) (v : ρ) (b : ι → ℚ) (K : Finset ι) (cv : Conf ι) :=
  M.κ v cv.1 * (∏ s ∈ cv.1, b s / M.B) * ∏ y ∈ K, M.edge (cv.2 y) y

def HeadBound (M : Model ι ρ) (v : ρ) (N : Finset ι) (C : Finset (Conf ι))
    (b direct : ι → ℚ) (fee : ℚ) : Prop :=
  ∀ K ⊆ N, ∑ cv ∈ C with heads N cv = K, M.headTerm v b K cv ≤
    fee * ∏ y ∈ K, direct y / M.B

omit [Fintype ρ] [LinearOrder ρ] in
theorem head_split (N : Finset ι) (b : ι → ℚ) (cv : Conf ι) :
    term M v N b cv =
      M.headTerm v b (heads N cv) cv * ∏ y ∈ N \ heads N cv, b y / M.B := by
  have eq : ∀ y, phi M N b y (cv.2 y) =
      (if y ∈ heads N cv then M.edge (cv.2 y) y else 1) *
      (if y ∈ N \ heads N cv then b y / M.B else 1) := by
    intro y
    by_cases h : y ∈ N <;> cases e : cv.2 y <;> simp [heads,phi,edge,e,h]
  unfold term headTerm
  simp_rw [eq]
  rw [prod_mul_distrib,prod_ite_mem,prod_ite_mem,univ_inter,univ_inter]
  simp only [mul_assoc]

omit [Fintype ρ] [LinearOrder ρ] in
theorem head_inner {N : Finset ι} {C : Finset (Conf ι)} {b direct : ι → ℚ} {fee : ℚ}
    (charge : M.HeadBound v N C b direct fee) (B0 : 0 < M.B) (b0 : ∀ y, 0 ≤ b y) :
    ∑ cv ∈ C, term M v N b cv ≤
      fee * ∏ y, (if y ∈ N then (b y + direct y) / M.B else 1) := by
  have map : ∀ cv ∈ C, heads N cv ∈ N.powerset :=
    fun cv _ => mem_powerset.mpr (filter_subset _ _)
  have add : ∀ y, (b y + direct y) / M.B = direct y / M.B + b y / M.B := by
    intro y; rw [add_comm,add_div]
  rw [← sum_fiberwise_of_maps_to map,prod_ite_mem,univ_inter]
  simp_rw [add]
  rw [prod_add,mul_sum]
  refine sum_le_sum fun K hK => ?_
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (charge K (mem_powerset.mp hK))
    (prod_nonneg fun y _ => div_nonneg (b0 y) B0.le))
  rw [sum_mul]
  refine le_of_eq (sum_congr rfl fun cv hcv => ?_)
  rw [head_split,(mem_filter.mp hcv).2]

theorem head_step (h : M.Hyp H P) (hlt : ∀ t ∈ I, v < t) (hv : v ∉ I)
    (b direct : ι → ℚ) (fee : ℚ) (b0 : ∀ y, 0 ≤ b y)
    (charge : ∀ c, M.ok I c → M.HeadBound v (nonheads M I c)
      (univ.filter (compat M v I c)) b direct fee) :
    M.total (insert v I) b ≤ fee * M.total I (fun y => b y + direct y) := by
  rw [total_split h hlt hv b, total, mul_sum]
  refine sum_le_sum fun c hc => ?_
  have ok := (mem_filter.mp hc).2
  have e : ∑ cv ∈ univ.filter (compat M v I c),
      M.weight (insert v I) b (Function.update c v cv) =
      (∑ cv ∈ univ.filter (compat M v I c), term M v (nonheads M I c) b cv) * rest M I c := by
    rw [sum_mul]
    exact sum_congr rfl fun cv hcv => weight_split h hlt hv b ok (mem_filter.mp hcv).2
  rw [e,weight_rest]
  have r0 : 0 ≤ rest M I c :=
    prod_nonneg fun t _ => mul_nonneg (h.κ0 _ _) (prod_nonneg fun y _ => edge_nonneg h _ y)
  refine (mul_le_mul_of_nonneg_right (head_inner (charge c ok) h.B0 b0) r0).trans ?_
  exact le_of_eq (by ring)

#print axioms head_step
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model

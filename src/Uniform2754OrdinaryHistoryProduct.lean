import Uniform2754OrdinaryHistoryRanks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Cover PhysicalRanks Finset Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 13500
variable {H : Type} [Fintype H] [DecidableEq H]

/-- The degrees count non-dark runs, final centers and final fresh owners. -/
def finish (T : ℕ → ℕ → ℕ → ℚ) : Series8 →+ ℚ :=
  (Finsupp.liftAddHom (fun d : Degree8 => AddMonoidHom.mulLeft (T d.1 d.2.1 d.2.2))).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

theorem evaluate (T : ℕ → ℕ → ℕ → ℚ) (x : ℚ) (i j k : ℕ) :
    finish T (C8 x * tagS8^i * (tagD8^j * tagM8^k)) = T i j k*x := by
  have e (d : Degree8) : finish T (entry8 d x) = T d.1 d.2.1 d.2.2 * x := by
    change Finsupp.liftAddHom _ (Finsupp.single d x) = _
    rw [Finsupp.liftAddHom_apply_single]
    rfl
  rw [show C8 x = entry8 0 x from rfl,tagS8,tagD8,tagM8,monomial8,monomial8,monomial8]
  simp only [entry8,AddMonoidAlgebra.single_mul_single,mul_one,zero_add]
  simp [Prod.mk_add_mk,Prod.smul_mk]
  exact e _

theorem settle (T : ℕ → ℕ → ℕ → ℚ) (x : ℚ) (i : ℕ)
    (W : H → Bool → ℚ) (g : H → Status) :
    finish T (C8 x * tagS8^i * ∏ j,piece (W j) (g j).live tagD8 tagM8) =
      x * amount W g (T i) := by
  rw [expand,amount,mul_sum,map_sum,mul_sum]
  apply sum_congr rfl
  intro s _
  rw [show C8 x * tagS8 ^ i * (C8 (weight W g s) *
      (tagD8 ^ (centers g).card * tagM8 ^ s.card)) =
      C8 (x * weight W g s) * tagS8 ^ i *
      (tagD8 ^ (centers g).card * tagM8 ^ s.card) by rw [map_mul];ring,evaluate]
  ring

def localSeries (u b : ℕ) (g : Status) (f : Run → ℚ)
    (W : Run → Bool → ℚ) (v : Run → Status) :=
  ∑ r ∈ (Paired.menu g u b).toFinset,
    C8 (fee u b g r * f r) * tagS8^(if r ≠ .dark then 1 else 0 : ℕ) *
      piece (W r) (v r).live tagD8 tagM8

theorem productFee (u b : ℕ) (g : H → Status) (f : H → Run → ℚ)
    (W : H → Run → Bool → ℚ) (v : H → Run → Status) (T : ℕ → ℕ → ℕ → ℚ) :
    totalFee u b g (fun r => (∏ j,f j (r j)) *
      amount (fun j => W j (r j)) (fun j => v j (r j)) (T (used r))) =
    finish T (∏ j,localSeries u b (g j) (f j) (W j) (v j)) := by
  unfold localSeries totalFee available
  rw [prod_univ_sum,map_sum]
  apply sum_congr rfl
  intro r _
  simp only [prod_mul_distrib,←map_prod,prod_pow_eq_pow_sum,←sum_filter,sum_const,
    smul_eq_mul,mul_one,used]
  rw [settle,mul_assoc]

variable {A : Type} [DecidableEq A]
def copiesOf (a : H → A) (i : A) := (univ.filter fun j => a j = i).card

omit [DecidableEq H] in
theorem groupSeries (a : H → A) (L : A → Series8) :
    (∏ j,L (a j)) = ∏ i ∈ univ.image a,L i ^ copiesOf a i := by
  rw [←prod_fiberwise_of_maps_to (f:=fun j => L (a j))
    (show ∀ j ∈ univ,a j ∈ univ.image a from fun j hj => mem_image_of_mem a hj)]
  apply prod_congr rfl
  intro i _
  rw [copiesOf,←prod_const]
  apply prod_congr rfl
  intro j hj
  rw [(mem_filter.mp hj).2]

#print axioms productFee
#print axioms groupSeries
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754

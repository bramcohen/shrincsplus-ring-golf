import RootResidualBill
import RootActiveCertContribution
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootPrice
open Shared
open _root_.Short2755.Primary.Grid.Join.Measure
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 5000
open Rank Rank.Light
open Rank.Light.Residual
variable (i : Fin 31) (B : Fin (load i) → Rank.Path) (k : ℕ)
def ratioMax (k : ℕ) := scale * ((25:ℚ)/Zm) * ((9:ℚ)/255)^k * (7092/(1020*2548)) *
  (18*4) / 2^50
def penaltyMax (k : ℕ) := ratioMax k / (2*d .equal)
theorem boundClean (h : layer i = 0) (l : load i ≤ 18) :
    limitSum i B (clean i B k) ≤ ratioMax k := by
  have nn : 0 ≤ unitMass i := positive i
  have perTarget (p : Rank.Path) (hp : p ∈ clean i B k) :
      Residual.cap i B p ≤ unitMass i * ((9:ℚ)/255)^k * (7092/(1020*2548)) := by
    obtain ⟨hk,ho⟩ := (mem_filter.mp hp).2
    unfold Residual.cap Residual.discount
    rw [if_pos ho]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) nn
  unfold limitSum ratioMax
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (sum_le_sum perTarget).trans
  rw [sum_const,nsmul_eq_mul,mul_comm ((clean i B k).card : ℚ)]
  have ne : scale * ((25:ℚ)/Zm) = unitMass i := by
    unfold unitMass
    rw [h]; rfl
  rw [ne]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast (countClean i B k).trans (Nat.mul_le_mul_right 4 l)

theorem mixed (h : layer i = 0) (l : load i ≤ 18) :
    umean (Draw i) (fun x => price (observed i B x)) ≤
      umean (Draw i) (fun x => price (remaining i B (clean i B k) x)) +
        penaltyMax k * umean (Draw i) (observed i B) := by
  let s := clean i B k
  have hd := (repricing .equal).1
  have temp (x : Draw i) : price (observed i B x) ≤ price (remaining i B s x) +
      strip i B s x * observed i B x / (2*d .equal) := by
    have hf := Light.floor i B s x
    have a := Residual.marginal (sub_nonneg.mpr hf.2.1) hf.1
    rw [sub_add_cancel] at a
    exact a
  apply (umean_mono temp).trans
  rw [umean_add]
  apply add_le_add le_rfl
  unfold penaltyMax
  rw [div_mul_eq_mul_div,routeMean]
  simp only [div_eq_mul_inv,umean_mul_right]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have m : 0 ≤ mass i B := by
    rw [←routeMean]
    exact umean_nonneg fun x => (Light.floor i B ∅ x).1.trans (Light.floor i B ∅ x).2.1
  exact (Residual.cross i B s).trans
    (mul_le_mul_of_nonneg_right (boundClean i B k h l) m)

theorem perCell (h : layer i = 0) (l : load i ≤ 18) :
    cell i price ≤ leftCell i k price + penaltyMax k * cell i id := by
  unfold cell leftCell
  rw [byRoute,byRoute i id,mul_left_comm (penaltyMax k),←mul_add]
  apply mul_le_mul_of_nonneg_left _ (Cells.nonneg _ _)
  rw [←umean_mul_left,←umean_add]
  exact umean_mono fun b => mixed i b k h l

theorem priced : three price - restThree k price ≤ penaltyMax k * three id := by
  have h := add_le_add (add_le_add (perCell 6 k rfl (by decide))
      (perCell 7 k rfl (by decide))) (perCell 8 k rfl (by decide))
  unfold three restThree
  rw [mul_add,mul_add]
  linarith only [h]
#print axioms priced
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert

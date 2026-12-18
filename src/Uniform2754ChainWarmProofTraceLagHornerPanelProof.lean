import Uniform2754ChainWarmProofTraceLagHornerPanel
import Uniform2754ChainWarmProofTraceLagHornerApplyEq
namespace WarmCore.Intake.Light.Lag.Horner.Panel
open Finset Polynomial WarmCore.Token Uniform2754.Small.Packed
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000
set_option exponentiation.threshold 2048
noncomputable section

private theorem accumulation (f : ℕ → ℕ) (n : ℕ) : accumulate f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [accumulate,ih,sum_range_succ]

def slots (f : ℕ → ℕ) (n : ℕ) : ℕ[X] := ∑ i ∈ range n, C (f i)*X^i

theorem read_slot (f : ℕ → ℕ) {i n : ℕ} (h : i<n) :
    (slots f n).coeff i = f i := by
  rw [slots,finsetSum_coeff,sum_eq_single_of_mem i (mem_range.mpr h)]
  · simp
  intro j _ hj
  simp [Ne.symm hj]

theorem packed_slots (f : ℕ → ℕ) (n w : ℕ) :
    (slots f n).eval (2^w) = pack w f n := by
  induction n with
  | zero => simp [slots,pack]
  | succ n ih =>
    rw [pack,←ih,slots,slots,sum_range_succ,eval_add,eval_mul,eval_C,eval_pow,eval_X,
      ←pow_mul,Nat.mul_comm w,Nat.shiftLeft_eq]

theorem total_slots (f : ℕ → ℕ) (n : ℕ) :
    (slots f n).eval 1 = accumulate f n := by
  simp [slots,eval_finsetSum,accumulation]

def layer (E : Cube) (j b h : ℕ) : ℕ[X] :=
  slots (fun i => bill E j b h (i/7) (i%7)) 112

def expanded (E : Cube) (j b : ℕ) (f : ℕ → ℕ) : ℕ[X] :=
  ∑ h ∈ range (b+1), C (f h)*layer E j b h

theorem read_layer (E : Cube) (j b h v c : ℕ) (hv : v < 16) (hc : c < 7) :
    (layer E j b h).coeff (v*7+c) = bill E j b h v c := by
  rw [layer,read_slot _ (by omega),show (v*7+c)/7=v by omega,show (v*7+c)%7=c by omega]

theorem panelRead (q cap k j b p m v c : ℕ) (F E : Cube) (Z₁ Z₂ : Schedule) (slope : Bool)
    (fit : totalBand q cap k j b p m F E Z₁ Z₂ < 2^1472)
    (hv : v < 16) (hc : c < 7) :
    readBand (priceBand q cap k j b p m F E Z₁ Z₂ slope) v c =
      ∑ h ∈ range (b+1), bill E j b h v c *
        (if slope then
          applyPrices q cap k b h p (fun n t => price F m k n t j) Z₂ -
          applyPrices q cap k b h p (fun n t => price F m k n t j) Z₁
        else applyPrices q cap k b h p (fun n t => price F m k n t j) Z₁) := by
  let A := fun h => applyPrices q cap k b h p (fun n t => price F m k n t j) Z₁
  let B := fun h => applyPrices q cap k b h p (fun n t => price F m k n t j) Z₂
  let w := fun h => if slope then B h-A h else A h
  have lim : (expanded E j b w).eval 1 < 2^1472 := by
    refine lt_of_le_of_lt ?_ fit
    simp only [expanded,layer,eval_finsetSum,eval_mul,eval_C,total_slots,totalBand,accumulation]
    apply sum_le_sum
    intro h _
    apply Nat.mul_le_mul_right
    change w h ≤ A h+B h
    unfold w
    split <;> omega
  have z : priceBand q cap k j b p m F E Z₁ Z₂ slope =
      (expanded E j b w).eval (2^1472) := by
    simp only [priceBand,accumulation,expanded,layer,eval_finsetSum,eval_mul,eval_C,packed_slots,grouped]
    rfl
  rw [readBand,z,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,pow_mul]
  change limb (2^1472) _ _ = _
  rw [polynomial_limb _ _ lim,expanded,finsetSum_coeff]
  apply sum_congr rfl
  intro h _
  rw [coeff_C_mul,read_layer _ _ _ _ _ _ hv hc,mul_comm]

#print axioms panelRead

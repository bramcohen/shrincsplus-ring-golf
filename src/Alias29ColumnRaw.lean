import Alias29ColumnFiber
import Alias29Scan
namespace Short2755.Primary.RootGame.Alias29.Column
open Finset ShrincsGolfCandidate.CodeW
open _root_.Alias29.Shortage (merkleNodeOf toNat_merkle Ans HI_A card_ans)
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

def decode (x : Ans) : Label :=
  let k := (merkleNodeOf x).toNat
  (⟨k%524288,Nat.mod_lt _ (by decide)⟩,⟨k/524288,by
    dsimp only [k]
    rw [toNat_merkle]
    have hi : HI_A = 131 := rfl
    have n : cols = 131 * 2^101 := rfl
    rw [hi,n]
    omega⟩)

theorem num (x : Ans) : number (decode x) = (merkleNodeOf x).toNat := by
  unfold number decode
  dsimp only
  omega

def rate : ℚ := 1 + 66/2^64

theorem maxRatio (y : Label) :
    ((pre decode y).card:ℚ) / Fintype.card Ans ≤ rate / Fintype.card Label := by
  have h1 : (pre decode y).card ≤ #(range (2^8) ×ˢ (range (2^64/131+1) ×ˢ range (2^64))) := by
    refine card_le_card_of_injOn (fun v => (v.toNat/2^120%2^8,v.toNat/2^128%2^64/HI_A,v.toNat/2^192))
      (fun v _ => ?_) fun v hv w hw e => ?_
    · have := v.isLt
      simp only [coe_product, Set.mem_prod, coe_range, Set.mem_Iio, show HI_A = 131 from rfl]
      omega
    · have eq := (mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm
      have e1 := (num v).symm.trans ((congrArg number eq).trans (num w))
      rw [toNat_merkle, toNat_merkle] at e1
      simp only [Prod.mk.injEq, show HI_A = 131 from rfl] at e e1
      apply BitVec.eq_of_toNat_eq
      omega
  rw [card_product,card_product,card_range,card_range,card_range] at h1
  rw [card_ans,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr h1) (by positivity)).trans (by decide +kernel)

def delta := (78:ℚ)/10^15
def rho : ℚ := 1+1/2^129
theorem scale {m : ℕ} (hm : m ≤ 21549) : rate^m * rho * (1-delta) ≤ 1 := by
  let d := (66:ℚ)/2^64
  have h : rho * (1-delta) ≤ (1+(-d))^m := by
    refine le_trans ?_ (one_add_mul_le_pow (by decide +kernel : -2 ≤ -d) m)
    have le : (m:ℚ) ≤ 21549 := by exact_mod_cast hm
    have z : rho*(1-delta) ≤ 1+21549*(-d) := by decide +kernel
    exact z.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right le (by decide +kernel)))
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg (by decide +kernel : 0 ≤ rate) m)).trans ?_
  rw [←mul_pow]
  exact pow_le_one₀ (by decide +kernel) (by decide +kernel)

#print axioms maxRatio
#print axioms scale
end
end Short2755.Primary.RootGame.Alias29.Column

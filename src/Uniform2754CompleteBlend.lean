import Uniform2754CompleteReuseGrid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j B q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

/-- Group the two trailing windows before assigning any of the b choices. -/
def blend (n : ℕ) (T : Grid) (i x b v l : ℕ) :=
  ∑ d ∈ range (v+1), T ⟨i,x,b,v-d,d⟩ * phiNum n (v-d) d l

theorem reuse_blend (n : ℕ) (T : Grid) (w : Rolling.Census) :
    reuseGrid n T w =
      w.a.factorial * ∑ j ∈ range (w.a+1), (w.c+j).choose j *
        blend n T w.centers w.b (w.c+j) (w.d+(w.a-j)) (w.a-j) := by
  rw [reuseGrid,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have a : j+(w.a-j)=w.a := by have := mem_range.mp hj; omega
  rw [blend,mul_sum,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [reuseNum,before,a]
  ring

/-- The low-order digit records the choice of no labels from c and d.
Each higher digit records one more reuse. -/
def blendWord (R n : ℕ) (T : Grid) (i x b v : ℕ) :=
  ∑ d ∈ range (v+1), T ⟨i,x,b,v-d,d⟩ * (1+R)^(v-d) * (3+R)^d * 3^(n-d)

theorem phi_word (R n c d : ℕ) (hd : d ≤ n) :
    (∑ l ∈ range (c+d+1), phiNum n c d l * R^l) =
      (1+R)^c * (3+R)^d * 3^(n-d) := by
  simp only [phiNum,sum_mul,ite_mul,zero_mul]
  rw [sum_comm,add_comm 1 R,add_comm 3 R,add_pow,add_pow,sum_mul,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm,mul_sum,sum_mul]
  refine sum_congr rfl fun t ht => ?_
  have mem : j+t ∈ range (c+d+1) := by
    simp only [mem_range] at *
    omega
  rw [sum_eq_single_of_mem (j+t) mem]
  · have eq : n-t = (d-t)+(n-d) := by have := mem_range.mp ht; omega
    rw [if_pos rfl,eq,pow_add,pow_add]
    simp only [one_pow,Nat.cast_id]
    ring
  intro l _ ne
  rw [if_neg (Ne.symm ne)]

theorem blend_pack (R n : ℕ) (T : Grid) (i x b v : ℕ) (hv : v ≤ n) :
    _root_.Alias29.Radix.encode R (v+1) (blend n T i x b v) =
      blendWord R n T i x b v := by
  simp only [_root_.Alias29.Radix.encode,blend,sum_mul,blendWord]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have le := Nat.le_of_lt_succ (mem_range.mp hd)
  have h := phi_word R n (v-d) d (le.trans hv)
  rw [Nat.sub_add_cancel le] at h
  simp only [mul_assoc]
  rw [← mul_sum,h]
  ring

#print axioms blend_pack

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

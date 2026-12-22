import Uniform2754CompleteCurve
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

/-- Integer numerator of the discounted choices in windows c and d.
Use the same power of three for all source rows of one tier. -/
def phiNum (n c d l : ℕ) :=
  ∑ r ∈ range (c+1), ∑ t ∈ range (d+1), if r+t=l then
    c.choose r * d.choose t * 3^(n-t) else 0

theorem phiNum_eq (n c d l : ℕ) (hd : d ≤ n) :
    (phiNum n c d l : ℚ) = Rolling.phi c d l * 3^n := by
  simp only [phiNum,Rolling.phi,Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun r _ => sum_congr rfl fun t ht => ?_
  have h : t ≤ n := (Nat.le_of_lt_succ (mem_range.mp ht)).trans hd
  by_cases u : r+t=l
  · simp only [if_pos u,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow]
    field_simp
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel h]
  simp [u]

def reuseNum (n : ℕ) (p : Rolling.Census) (j l : ℕ) :=
  (j+l).factorial * p.b.choose j * phiNum n p.c p.d l

theorem reuseNum_eq (n : ℕ) (p : Rolling.Census) (j l : ℕ) (hp : p.load ≤ n) :
    (reuseNum n p j l : ℚ) = Rolling.reuse p.b p.c p.d j l * 3^n := by
  have h : p.d ≤ n := by unfold Rolling.Census.load at hp;omega
  simp only [reuseNum,Rolling.reuse,Nat.cast_mul,phiNum_eq _ _ _ _ h,mul_assoc]

#print axioms reuseNum_eq

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

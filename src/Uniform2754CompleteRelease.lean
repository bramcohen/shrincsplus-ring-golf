import Uniform2754CompletePhi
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

def radix (e : Bool) : ℕ := if e then 256 else 512

def releaseNum (n : ℕ) (e : Bool) (w : Rolling.Block) (i : ℕ) :=
  w.departures.choose i * radix e ^ (n-i)

theorem radix_pos (e : Bool) : 0 < radix e := by cases e <;> decide

theorem releaseNum_eq (n : ℕ) (e : Bool) (w : Rolling.Block) (i : ℕ) (h : i ≤ n) :
    (releaseNum n e w i : ℚ) = Rolling.release e w i * (radix e : ℚ)^n := by
  have u : (if e then (256:ℚ) else 512) = (radix e : ℚ) := by cases e <;> norm_num [radix]
  have p : (0:ℚ) < radix e := by exact_mod_cast radix_pos e
  rw [Rolling.release,u,releaseNum,Nat.cast_mul,Nat.cast_pow,one_div,inv_pow]
  field_simp
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel h]

def advanceNum (n : ℕ) (e : Bool) (σ : CarrierAccept.Shape) (p z : Rolling.Census) (j l : ℕ) :=
  let w := unitOf σ
  if Rolling.admissible w p j l ∧ Rolling.changed e w p j l = z then
    releaseNum n e w (j+l-w.returns) else 0

theorem advanceNum_eq (n : ℕ) (e : Bool) (σ : CarrierAccept.Shape) (p z : Rolling.Census)
    (j l : ℕ) (hp : p.load ≤ n) :
    (advanceNum n e σ p z j l : ℚ) =
      Rolling.advance e (unitOf σ) p z j l * (radix e : ℚ)^n := by
  by_cases a : Rolling.admissible (unitOf σ) p j l ∧ Rolling.changed e (unitOf σ) p j l=z
  · have h : j+l-(unitOf σ).returns ≤ n := by
      have hj := a.1.2.1
      have hl := a.1.2.2.1
      unfold Rolling.Census.load at hp
      omega
    simp only [advanceNum,Rolling.advance,if_pos a,Rolling.localFee,releaseNum_eq _ _ _ _ h]
    simp [unitOf]
  simp [advanceNum,Rolling.advance,a]

#print axioms advanceNum_eq

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

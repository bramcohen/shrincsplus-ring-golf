import Uniform2754CompleteTerminalBook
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

open _root_.Alias29.FastEnd

def roundAbove (x y : ℕ) := (x+y-1)/y

theorem roundAbove_spec (x y : ℕ) (hy : 0 < y) :
    x ≤ roundAbove x y * y ∧ roundAbove x y * y < x+y := by
  unfold roundAbove
  rw [Nat.mul_comm]
  have a := Nat.mod_add_div (x+y-1) y
  have b := Nat.mod_lt (x+y-1) hy
  omega

def terminalGrid (Q : ℕ) (p : Rolling.Census) :=
  if p = Rolling.terminal p.centers p.b then
    roundAbove ((result8 p.centers p.b).toNat * Q) (endDen p.centers p.b)
  else 0

theorem terminalGrid_cap (Q : ℕ) (pos : 0 < Q) (p : Rolling.Census) :
    endTable p ≤ (terminalGrid Q p : ℚ) / Q := by
  refine lastCap p.load Q pos _ ?_ p le_rfl
  intro k h _
  simpa [terminalGrid,Rolling.terminal] using
    (roundAbove_spec ((result8 k h).toNat * Q) _ (endDen_pos k h)).1

#print axioms terminalGrid_cap
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

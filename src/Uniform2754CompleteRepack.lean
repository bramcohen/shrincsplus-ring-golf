import Uniform2754CompleteRankFront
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

abbrev PrefixCode (n : ℕ) := (Fin (n+1) → Fin 64) × DrawRanks n

def drawOf (z : Bucket n × Ticket) : DrawRanks n := (z.2.2,fun i => (z.1 i).2)

def repack (B s : ℕ) (V : Bucket n × Ticket → Fin n → Role)
    (p : (Bucket n × Ticket) × DrawRanks n) : Round n × PrefixCode n :=
  ((front s p.2 (drawOf p.1),turnTape p.1.2,seedsOf B p.1.1 (V p.1)),
    owners p.1,front s (drawOf p.1) p.2)

theorem repackInj (B s : ℕ) (V : Bucket n × Ticket → Fin n → Role) :
    Function.Injective (repack B s V) := by
  rintro ⟨z,u⟩ ⟨y,v⟩ e
  change ((front s u (drawOf z),turnTape z.2,seedsOf B z.1 (V z)),
      owners z,front s (drawOf z) u) = ((front s v (drawOf y),turnTape y.2,seedsOf B y.1 (V y)),
      owners y,front s (drawOf y) v) at e
  obtain ⟨⟨a,t⟩,o,c⟩ := (show (_ ∧ _) ∧ _ ∧ _ from
    ⟨Prod.mk.inj (Prod.mk.inj e).1,Prod.mk.inj (Prod.mk.inj e).2⟩)
  have eq : drawOf z = drawOf y := by
    exact (frontBack s (drawOf z) u).symm.trans ((congrArg₂ (front s) c a).trans (frontBack ..))
  have r : roundOf B z.1 z.2 (V z) = roundOf B y.1 y.2 (V y) := Prod.ext eq t
  obtain ⟨b,x⟩ := round_inj r (by simpa [owners] using congrFun o 0)
    (fun i => by simpa [owners] using congrFun o i.succ)
  exact Prod.ext (Prod.ext b x)
    ((frontBack s u (drawOf z)).symm.trans ((congrArg₂ (front s) a c).trans (frontBack ..)))

#print axioms repackInj
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

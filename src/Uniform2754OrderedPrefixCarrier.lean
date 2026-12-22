import Uniform2754CompleteCarrierTable
import Uniform2754OrderedPrefixMarkers
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

namespace OrderedPrefix

/-- The policy tier counts the auxiliary carrier. -/
def roll (H : ℕ) (d : ℕ) : Rolling.Step :=
  (binTable H (rationalMenu (2^576*(2^256)^4)
    (invoiceMenu H H (Wave.Complete.packed H) (2^576) (2^256) d))).step d

def chargeRow (H s k lag : ℕ) (rs : List Marker) (P : ℕ → ℚ) :=
  ∑ f ∈ range (H-k-rs.length+1), P f *
    visit lag rs (sideRow (rawTable s (roll H)) H k rs.length f)

def packedRow (H s k lag : ℕ) (rs : List Marker) (P : ℕ → ℚ) :=
  contract (carrierTable H H (Wave.Complete.packed H) s) (2^512) H k rs.length P
    (polynomial lag rs)

theorem chargeRow_cap {s H : ℕ} (hs : s ≤ 36) (four : s%4 = 0)
    (k lag : ℕ) (rs : List Marker) (room : k + rs.length ≤ H)
    (P : ℕ → ℚ) (positive : ∀ f, 0 ≤ P f) :
    chargeRow H s k lag rs P ≤ packedRow H s k lag rs P := by
  have h := fullSteps (n:=H) (s:=s) (Q:=2^512) (R:=2^576*(2^256)^4)
    (by positivity) (by positivity) (invoiceMenu H H (Wave.Complete.packed H) (2^576) (2^256))
  unfold chargeRow
  simp_rw [visit_eq]
  exact opening_cap hs four h.steps k rs.length room P positive _ (polynomial_legal lag rs)

#print axioms chargeRow_cap
end OrderedPrefix
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

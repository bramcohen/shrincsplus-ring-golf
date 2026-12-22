import Uniform2754CompleteSuffixCount
import Uniform2754HighLoadCarrierTapePaid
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

/-- A projected suffix invoice. The rows can use different prefixes
and different owner sets. The anchor and the offered start are shared. -/
theorem suffixBins (h4 : s%4=0) (hs : s ≤ 36) (hB : B ≤ s) (h26 : B ≤ 26) (hj : j < s)
    (P : Occurrence) (S : J → Tape → Fin n → Finset Seed)
    (H : J → Fin n → Bool) (O : J → Finset (Fin (n+1) → Fin 64))
    (suf : ∀ b x, P k n b x → HighSource.suffix k n x j b)
    (cover : ∀ b x, P k n b x → ∀ vs, (∀ i, firstContact k B x (b i) (vs i)) →
      ∃ a, rowFits B s (S a) (H a) (O a) (b,x) vs)
    (C : J → Tape → Fin n → Account) (acc : Accounts' n s B S H C)
    (wave : WaveCap n q f)
    (g : ℕ) (M : Policies) (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (bound : ∀ d∈datesFrom s, CarrierSupply.BinBound (n:=n) g q f d M (W d)) :
    occurrenceCost P k n ≤ Forest.Physical.CarrierBridge.price k n n (fun a => (O a).card)
      (fun a => rateOf' (S a) (C a) (H a) s
        (CarrierRolled.rolled fun d => (CarrierSupply.binTable n (W d)).step d)) :=
  suffixPrice h4 hs hB h26 hj P S H O _ suf cover
    (paidClose' S (fun _ => univ) H C h26 h4 hs wave acc g M W bound)

#print axioms suffixBins
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

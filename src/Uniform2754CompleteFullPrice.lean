import Uniform2754CompletePriced
import Uniform2754CompleteMenuValue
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

/-- The price of a census level using only integer operations after fixing
the two menu resolutions and the rolling resolution. -/
def fullPrice (n q f Q U V s i : ℕ) :=
  degreeNum (fullGrid n Q (U*V^4) (invoiceMenu n q f U V) s) i

theorem fullRows (lo : 4 ≤ s) (h4 : s%4=0) (hs : s ≤ 36) (hB : B ≤ s) (h26 : B ≤ 26) (hj : j < s)
    (P : Occurrence) (S : J → Tape → Fin n → Finset Seed)
    (O : J → Finset (PrefixCode n))
    (suf : ∀ b x, P k n b x → HighSource.suffix k n x j b)
    (cover : ∀ b x, P k n b x → ∀ vs, (∀ i, firstContact k B x (b i) (vs i)) →
      ∃ a, (∀ u, (owners (b,x),front s (drawOf (b,x)) u) ∈ O a) ∧
        ∀ i, seedsOf B b vs i ∈ S a (turnTape x) i)
    (d : J → Tape → Fin n → ℚ)
    (ok : ∀ i t l, Coins.stable (S i t l))
    (inv : ∀ i (b : Bonus n) t, S i (Coins.shift b t) = S i t)
    (den : ∀ i t l, Density.bounded s (S i t l) (d i t l))
    (wave : WaveCap n q f)
    {Q U V : ℕ} (hq : 0 < Q) (hu : 0 < U) (hv : 0 < V)
    (r : J → Fin n → ℚ × ℚ)
    (rate : ∀ i t l, ((Density.poolAt B s (S i t l) t false).card : ℚ) ≤ (r i l).1 * 2^46 ∧
      d i t l ≤ (r i l).2) :
    occurrenceCost P k n ≤ Load.unitCap k *
      ∑ i, codeMass (O i) * Signed.mix (List.ofFn (r i)) (fun k => (fullPrice n q f Q U V s k : ℚ)/Q) 0 := by
  exact pricedRows h4 hs hB h26 hj P S O suf cover d ok inv den wave
    (closedMenus hu hv lo hs h4)
    (fullSteps (n:=n) (s:=s) hq (show 0 < U*V^4 by positivity) (invoiceMenu n q f U V)) r rate

#print axioms fullRows
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

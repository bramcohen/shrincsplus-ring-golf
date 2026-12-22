import Uniform2754CompleteIdleBins
import Uniform2754CompleteQuotientBins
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
variable {n s j q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

theorem idleQuotientBins (h4 : s%4=0) (hs : s ≤ 36) (hj : j < s)
    (P : Occurrence) (S : J → Tape → Fin n → Finset Seed)
    (H : J → Fin n → Bool) (O : J → Finset (PrefixCode n))
    (suf : ∀ b x, P k n b x → HighSource.suffix k n x j b)
    (cover : ∀ b x, P k n b x → ∀ vs, (∀ i, firstContact k 0 x (b i) (vs i)) →
      ∃ a, quotientFits k s (S a) (H a) (O a) (b,x) vs)
    (C : J → Tape → Fin n → Account) (acc : Accounts' n s 0 S H C)
    (d : J → Tape → Fin n → ℚ) (lim : ∀ i t, Limits s (S i t) (C i t) (d i t))
    (wave : WaveCap n q f)
    (g : ℕ) (M : Policies) (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (bound : ∀ d∈datesFrom s, CarrierSupply.BinBound (n:=n) g q f d M (W d)) :
    occurrenceCost P k n ≤ Load.unitCap k *
      ((∑ i, idleRate (d i) (S i) (C i) (H i) s (fun b => (binTable n (W b)).step b) *
        Fintype.card Tape * (O i).card) / Fintype.card Ticket) / Fintype.card (Bucket n) := by
  let L := fun b => (binTable n (W b)).step b
  refine quotientPrice (q:=q) (f:=f) h4 hs hj P S H O
    (fun i => idleRate (d i) (S i) (C i) (H i) s L) suf cover ?_
  intro i
  have accept : ∀ b∈datesFrom s,Colors.accepts (n:=n) g q f b M (L b) :=
    accept_of_menu (canonicalMenu fun b => binTable n (W b)) (fun b => binTable n (W b))
      (fun _ _ => List.mem_singleton_self _)
      (fun b _ => canonicalCovers (fun b => binTable n (W b)) b)
      (fun b m => suppliesOf (bound b m))
  exact Idle.idleRolling (E:=endTariff) (T:=rolled L) (L:=L) (by omega : 0 ≤ 44)
    (calendarFrom h4 hs) wave.hq wave.vr univ
    (fun _ => _root_.le_max_left _ _) (fun _ => _root_.le_max_right _ _)
    (acc.ok i) (acc.inv i) (H i) (C i) (acc.initial i) (acc.hot i) (lim i) g M
    (rolledGood L) (tariffEnd (rolledGood L) (fun k h _ => rolledPay L k h))
    accept (rolledSteps L h4 hs) (startSet (H i)) (startMem (H i))

#print axioms idleQuotientBins
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

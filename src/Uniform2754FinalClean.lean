import Uniform2754FinalAverage
import Uniform2754FinalReserve
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail
open Reentry Reentry.Ledger2754
namespace Final2754
def reference : Key where
  m := Search.bare
  t := fun _ _ _ _ _ => 0
  oth := pure false
  other := by rw [expectedValue_pure,ind_of_not (by decide : ¬false=true)]; exact bot_le

variable {room : ℚ} (fit : Fits room) (ok : 0 ≤ room+Draw2754.gain)
include fit ok in
theorem scaled_avg {K : Type} [Fintype K] (ν : Law K) (u : K → Key)
    (w : Row) (hw : w ∈ tightTable) (lo : 380688 ≤ w.lo) (hi : w.lo ≤ w.hi) :
    Sm.avg ν u (2^40+w.cap) ≤ 1/2/scaled := by
  have L := Ledger2754.unscaled fit ok
  obtain ⟨r,hr⟩ := AllRows.coverage w hw
  exact scaledMean ν u (fun _ => (Adv.done : Adv Salt Unit Answer)) w.lo w actualLaw largeLaw
    hr lo (.inl le_rfl) hw hi L.pool L.hd L.mean L.reg L.hc L.nx L.ny L.localPrice headerOK

include fit ok in
theorem clean : Clean := by
  have h := scaled_avg fit ok oneKey (fun _ => reference) tightO
    (by simp [tightTable]) (by decide +kernel) (by decide +kernel)
  unfold Sm.avg at h
  rw [RootGame.const] at h
  exact ⟨reference,rfl,h⟩

include fit ok in
theorem short_mean {K : Type} [Fintype K] (ν : Law K) (u : K → Key) :
    Sm.avg ν u (2^40+tightG.cap) ≤ 1/2/scaled :=
  scaled_avg fit ok ν u tightG (by simp [tightTable]) (by decide +kernel) (by decide +kernel)

#print axioms clean
#print axioms short_mean
end Final2754
end
end Short2755.Primary.RootGame.Alias29.External

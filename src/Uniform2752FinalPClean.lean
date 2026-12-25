import Uniform2752FinalPAverage
import Uniform2754FinalClean
set_option autoImplicit false
/-! Parametric twins of `scaled_avg`, `clean` and `short_mean` of
`Uniform2754FinalClean`. The pair `fit`, `ok` is replaced by the single input
`RawAux`, which carries the two raw ledger facts and does not mention the point. -/
namespace Short2755.Primary.RootGame.Alias29.External.Final2752P
open Short2755.Primary.RootGame.Alias29.External.Final2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
variable {S : _root_.Short2755.Primary.RootGame.Alias29.External.Final2752P.ScanSheet}
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail
open Reentry
open Final2754

structure RawAux (S : ScanSheet) : Prop where
  mean : Reentry.actualGrid.sumFee Load.linearFee ≤ S.linCap/10^6
  hc : Reentry.actualHeavy.pooledCost + 2/10^16 ≤ S.heavyCap/10^6

theorem scaled_avg (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan S P) (raw : RawAux S)
    {K : Type} [Fintype K] (ν : Law K) (u : K → Key)
    (w : Row) (hw : w ∈ tightTable) (lo : 380688 ≤ w.lo) (hi : w.lo ≤ w.hi) :
    Sm.avg ν u (2^40+w.cap) ≤ 1/2/scaled P := by
  obtain ⟨r,hr⟩ := AllRows.coverage w hw
  exact scaledMeanP ν u (fun _ => (Adv.done : Adv Salt Unit Answer)) w.lo w actualLaw largeLaw
    P hK hr lo (.inl le_rfl) hw hi raw.mean raw.hc lowPos abovePos
    (fun k n b => (rangeCover k n b).le) External.headerOK

theorem clean (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan S P) (raw : RawAux S) :
    Clean P := by
  have h := scaled_avg P hK raw oneKey (fun _ => reference) tightO
    (by simp [tightTable]) (by decide +kernel) (by decide +kernel)
  unfold Sm.avg at h
  rw [RootGame.const] at h
  exact ⟨reference,rfl,h⟩

theorem short_mean (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan S P) (raw : RawAux S)
    {K : Type} [Fintype K] (ν : Law K) (u : K → Key) :
    Sm.avg ν u (2^40+tightG.cap) ≤ 1/2/scaled P :=
  scaled_avg P hK raw ν u tightG (by simp [tightTable]) (by decide +kernel) (by decide +kernel)

#print axioms clean
#print axioms short_mean
end
end Short2755.Primary.RootGame.Alias29.External.Final2752P
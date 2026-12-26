import Uniform2752FinalPLedgerP
import Uniform2752FinalPClean
import Uniform2752FinalPAverage
import Uniform2754FinalClean
import Uniform2754FinalPCases

/-!
Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752FinalPClean` (on main); changes: the argument `L : External.Ledger actualLaw largeLaw a d` becomes `L : External.LedgerP actualLaw largeLaw a d` (`LedgerP`: the fields of
`External.Ledger` without `reg`; `Uniform2752FinalPLedgerP`), and the declarations are renamed `scaled_avg`→`scaled_avgLP`, `clean`→`cleanLP`, `short_mean`→`short_meanLP`. Statements and proofs are otherwise those of the landed file (they use only
`L.mean`, `L.hc`, `L.hd`, `L.nx`, `L.ny`, `L.localPrice`). Joint satisfiability: as the landed statement; `External.Ledger.toP` gives a `LedgerP` from any `External.Ledger`.
-/
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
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
open Reentry
open Final2754P.Interval
theorem scaled_avgLP {H : ℕ} (hE : MeanCapEnds H) (P : _root_.Alias29.U2754.DigestP.Point)
    (hK : InScanH H P) {a d : ℚ} (L : External.LedgerP actualLaw largeLaw a d)
    {K : Type} [Fintype K] (ν : Law K) (u : K → Key)
    (w : Row) (hw : w ∈ tightTable) (lo : 380688 ≤ w.lo) (hi : w.lo ≤ w.hi) :
    Sm.avg ν u (2^40+w.cap) ≤ 1/2/Final2754P.scaled P := by
  obtain ⟨r,hr⟩ := AllRows.coverage w hw
  exact scaledMeanP ν u (fun _ => (Adv.done : Adv Salt Unit Answer)) w.lo w actualLaw largeLaw hE P hK
    hr lo (.inl le_rfl) hw hi L.mean (by linarith only [L.hc, L.hd]) L.nx L.ny L.localPrice
    _root_.Short2755.Primary.RootGame.Alias29.External.headerOK
theorem cleanLP {H : ℕ} (hE : MeanCapEnds H) (P : _root_.Alias29.U2754.DigestP.Point)
    (hK : InScanH H P) {a d : ℚ} (L : External.LedgerP actualLaw largeLaw a d) : Final2754P.Clean P := by
  have h := scaled_avgLP hE P hK L oneKey (fun _ => Final2754.reference) tightO
    (by simp [tightTable]) (by decide +kernel) (by decide +kernel)
  unfold Sm.avg at h
  rw [RootGame.const] at h
  exact ⟨Final2754.reference,rfl,h⟩
theorem short_meanLP {H : ℕ} (hE : MeanCapEnds H) (P : _root_.Alias29.U2754.DigestP.Point)
    (hK : InScanH H P) {a d : ℚ} (L : External.LedgerP actualLaw largeLaw a d)
    {K : Type} [Fintype K] (ν : Law K) (u : K → Key) :
    Sm.avg ν u (2^40+tightG.cap) ≤ 1/2/Final2754P.scaled P :=
  scaled_avgLP hE P hK L ν u tightG (by simp [tightTable]) (by decide +kernel) (by decide +kernel)

#print axioms scaled_avgLP
#print axioms cleanLP
#print axioms short_meanLP
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P

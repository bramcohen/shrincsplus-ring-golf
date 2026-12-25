import Uniform2752FinalPAverage
import Uniform2754FinalClean
import Uniform2754FinalPCases

/-! Statement and proofs; built by the lead before landing.

Note on the bound consumed here (`tighterMeanCapP`, through `scaledMeanP`): its row charge has only the flat `1/10^6`
where `Uniform2754FinalMean.tighterMeanCap` has `ceiling r = (19200 r + 3200 r^2)/10^6`. The missing `19200 r/10^6` is the
2,754 chain's discarded direct-fee forecast: `finishMeanP` drops `a`, `total`, `hd`, `regular` and fixes `z = reserve`,
so no term of that size is paid here. `PTail`'s `hL` uses `ratio P = P.K/4002`, so its header's remark that no premise
mentions `K` holds only up to that one hypothesis.

Parametric twins of `scaled_avg`, `clean` and `short_mean` (`Uniform2754FinalClean.lean:25`, `:34`, `:42`). The bound
`1/2/Final2754.scaled` becomes `1/2/Final2754P.scaled P`, and the old `scaledMean` becomes `scaledMeanP` of
`Uniform2752FinalPAverage` (through `tighterMeanCapP` of `Uniform2752FinalPMeanCap`).

The scan point `P` and the upper end `H` of the scan interval (`InScanH H P`) are PARAMETERS; the `K = 5713` instances are
the corollaries `scaled_avg_5713`, `clean_5713`, `short_mean_5713`, which instantiate `H := 5713` and discharge
`MeanCapEnds 5713` by `meanCapEnds_5713`.

Named hypotheses:
- `hE : MeanCapEnds H` and `hK : InScanH H P`, the acceptance interval (CandidateObligations items 1 and 15).
- `L : External.Ledger actualLaw largeLaw a d`, the unscaled ledger data (`a + d <= 22400`, `d <= 3200`, mean `<= 40000/10^6`,
  `reg`, `hc`, `nx`, `ny`, `localPrice`). In the old file this is `Ledger2754.unscaled fit ok`
  (`Uniform2754FinalReserve.lean:8`), built from the fixed-scale budget `Fits room`/`ok` at `4379/4002`; discharging `L`
  at that scale is exactly that theorem. A P-scaled budget (item `ledgerFunded`/`Fits` of the plan) is still open and is
  not assumed here.
`clean P` uses only `Final2754.reference`, which does not depend on `K`; `Clean P` needs nothing more.
Literals that are not functions of `K`: `380688`, `2^40`, `40000`, `3200`, `10^6`, the row tables `tightTable`, `tightG`,
`tightO`, and the reference point `4379` inside `MeanCapEnds`.
Joint satisfiability: `MeanCapEnds 5713` is proved, and `L` is inhabited by `Ledger2754.unscaled` whenever a fixed-scale
`Fits room` with `0 <= room + Draw2754.gain` exists, so the hypotheses are inhabited at `H = 5713`. -/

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

theorem scaled_avg {H : ℕ} (hE : MeanCapEnds H) (P : _root_.Alias29.U2754.DigestP.Point)
    (hK : InScanH H P) {a d : ℚ} (L : External.Ledger actualLaw largeLaw a d)
    {K : Type} [Fintype K] (ν : Law K) (u : K → Key)
    (w : Row) (hw : w ∈ tightTable) (lo : 380688 ≤ w.lo) (hi : w.lo ≤ w.hi) :
    Sm.avg ν u (2^40+w.cap) ≤ 1/2/Final2754P.scaled P := by
  obtain ⟨r,hr⟩ := AllRows.coverage w hw
  exact scaledMeanP ν u (fun _ => (Adv.done : Adv Salt Unit Answer)) w.lo w actualLaw largeLaw hE P hK
    hr lo (.inl le_rfl) hw hi L.mean (by linarith only [L.hc, L.hd]) L.nx L.ny L.localPrice
    _root_.Short2755.Primary.RootGame.Alias29.External.headerOK

theorem clean {H : ℕ} (hE : MeanCapEnds H) (P : _root_.Alias29.U2754.DigestP.Point)
    (hK : InScanH H P) {a d : ℚ} (L : External.Ledger actualLaw largeLaw a d) : Final2754P.Clean P := by
  have h := scaled_avg hE P hK L oneKey (fun _ => Final2754.reference) tightO
    (by simp [tightTable]) (by decide +kernel) (by decide +kernel)
  unfold Sm.avg at h
  rw [RootGame.const] at h
  exact ⟨Final2754.reference,rfl,h⟩

theorem short_mean {H : ℕ} (hE : MeanCapEnds H) (P : _root_.Alias29.U2754.DigestP.Point)
    (hK : InScanH H P) {a d : ℚ} (L : External.Ledger actualLaw largeLaw a d)
    {K : Type} [Fintype K] (ν : Law K) (u : K → Key) :
    Sm.avg ν u (2^40+tightG.cap) ≤ 1/2/Final2754P.scaled P :=
  scaled_avg hE P hK L ν u tightG (by simp [tightTable]) (by decide +kernel) (by decide +kernel)

/-- The `K = 5713` instance. -/
theorem scaled_avg_5713 (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan5713 P)
    {a d : ℚ} (L : External.Ledger actualLaw largeLaw a d)
    {K : Type} [Fintype K] (ν : Law K) (u : K → Key)
    (w : Row) (hw : w ∈ tightTable) (lo : 380688 ≤ w.lo) (hi : w.lo ≤ w.hi) :
    Sm.avg ν u (2^40+w.cap) ≤ 1/2/Final2754P.scaled P :=
  scaled_avg meanCapEnds_5713 P hK L ν u w hw lo hi

/-- The `K = 5713` instance. -/
theorem clean_5713 (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan5713 P)
    {a d : ℚ} (L : External.Ledger actualLaw largeLaw a d) : Final2754P.Clean P :=
  clean meanCapEnds_5713 P hK L

/-- The `K = 5713` instance. -/
theorem short_mean_5713 (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan5713 P)
    {a d : ℚ} (L : External.Ledger actualLaw largeLaw a d)
    {K : Type} [Fintype K] (ν : Law K) (u : K → Key) :
    Sm.avg ν u (2^40+tightG.cap) ≤ 1/2/Final2754P.scaled P :=
  short_mean meanCapEnds_5713 P hK L ν u

#print axioms scaled_avg
#print axioms clean
#print axioms short_mean
#print axioms scaled_avg_5713
#print axioms clean_5713
#print axioms short_mean_5713
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P

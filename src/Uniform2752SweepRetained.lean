import Uniform2752SweepDirected16
import Uniform2752SweepDirected32
import Uniform2752SweepDirected64
import Uniform2752SweepDonorCert16
import Uniform2752SweepDonorCert32
import Uniform2752SweepDonorCert64
import Uniform2752SweepTransport
import Uniform2752SweepSelectionSound
import Uniform2752SweepTransferSound

/-!
# Heavy `3.1` (`sweepRetained`) assembly

Combines `Uniform2752SweepDirected{16,32,64}.row_checked` (all 78 rows, `3.1.1` + `3.1.3` + `3.1.4`),
`Uniform2752SweepDonorCert{16,32,64}.donor_certs_ok` (all 624 triples), `Uniform2752SweepWaveBooks`
(`q = 46..73`), and `Uniform2752SweepSelectionCert.ratios_ok` (all 166 ratio tables).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Finset Contacts Paths Batch MiddleBand SweepMatrix SweepDirected
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- Width-dispatched `SweepParams` list (length 8, one per OLD endpoint) for live `(k, q)`. -/
def sweepRowParams (k : Fin 3) (q : ℕ) : List SweepParams :=
  match k.val with
  | 0 => SweepDirected16.rowParams (q - 46)
  | 1 => SweepDirected32.rowParams (q - 46)
  | _ => SweepDirected64.rowParams (q - 46)

/-- Width-dispatched `TripleCertData` list (length 8) for live `(k, q)`. -/
def sweepRowCerts (k : Fin 3) (q : ℕ) : List SweepSelectionCert.TripleCertData :=
  match k.val with
  | 0 => SweepDonorCert16.rowCerts (q - 46)
  | 1 => SweepDonorCert32.rowCerts (q - 46)
  | _ => SweepDonorCert64.rowCerts (q - 46)

/-- All 78 live rows pass `SweepDirected.checkRowBrackets` and the weighted `sweepTicks` bound. -/
theorem sweep_directed_all (k : Fin 3) (q : ℕ) (lo : 46 ≤ q) (hi : q < edgeCut k) :
    let r := checkRowBrackets k q (sweepRowParams k q)
    r.1 = true ∧ W k q * (MiddleBand.sweepCharge k q +
      (r.2 : ℚ) / ((2^200 * (16 * 2^k.val)^q : ℕ) : ℚ)) ≤ (sweepTicks k q : ℚ) := by
  fin_cases k
  · exact SweepDirected16.row_checked q lo hi
  · exact SweepDirected32.row_checked q lo hi
  · exact SweepDirected64.row_checked q lo hi

/-- All 78 × 8 = 624 live sweep triples pass `checkTripleSelection` and `checkTripleTransferDAG`. -/
theorem sweep_donor_certs_all (k : Fin 3) (q : ℕ) (lo : 46 ≤ q) (hi : q < edgeCut k) (j : Fin 8) :
    let tr := (sweepRowCerts k q).getD j.val ⟨0, 46, 4, 1, [], 0, [], []⟩
    let sp := (sweepRowParams k q).getD j.val ⟨[], [], 0⟩
    SweepSelectionCert.checkTripleSelection tr = true ∧
    SweepTransferGraph.checkTripleTransferDAG tr sp = true := by
  fin_cases k
  · have hcut : edgeCut 0 = 69 := by decide +kernel
    exact SweepDonorCert16.donor_certs_ok ⟨q - 46, by omega⟩ j
  · have hcut : edgeCut 1 = 73 := by decide +kernel
    exact SweepDonorCert32.donor_certs_ok ⟨q - 46, by omega⟩ j
  · have hcut : edgeCut 2 = 74 := by decide +kernel
    exact SweepDonorCert64.donor_certs_ok ⟨q - 46, by omega⟩ j

/-- Physical sweep history cap (`3.1.2`) for `sweepSchedule k (paramsOf (sweepRowParams k q))`. -/
def SweepCapAll : Prop :=
  ∀ (k : Fin 3) (q : ℕ), 46 ≤ q → q < edgeCut k →
    ∀ e ∈ MiddleBand.endpoints true false, ∀ h : History,
      accepts (pred8 e) e (decide (e = 1)) h.2 →
      prob q (fun a r =>
        (Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧ encode k a r = h) ≤
        startMass k q h.1 *
          productMass ((sweepSchedule k (paramsOf (sweepRowParams k q))).terminal e)
            ((sweepSchedule k (paramsOf (sweepRowParams k q))).block e) h.1 h.2

/-- Exact `HeavyInputs.sweepRetained` (`Uniform2752FinalAssembly2752.lean:36-38`) from `SweepCapAll`. -/
theorem sweepRetained_of_caps (hcap : SweepCapAll) :
    ∀ k i, i ∈ range 98 → live k i → 46 ≤ i + 1 →
      W k (i + 1) * (sweepCharge k (i + 1) + prob (i + 1) (fun a r =>
        Event.regular k a r ∧ sweepAllowed (MiddleBand.physical k (i + 1)) a r)) ≤
        sweepTicks k (i + 1) := by
  intro k i _ hlive hlo
  have hhi : i + 1 < edgeCut k := hlive.2
  have hdir := sweep_directed_all k (i + 1) hlo hhi
  exact sweep_of_directed_check k (i + 1) (sweepRowParams k (i + 1)) hdir.1 hdir.2
    (hcap k (i + 1) hlo hhi)

#print axioms sweep_directed_all
#print axioms sweep_donor_certs_all
#print axioms sweepRetained_of_caps
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort

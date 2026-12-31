import Alias29ExternalLedger

/-!
Statement and proofs; built by the lead before landing.

Statement first. `External.LedgerP x y a d`: the fields of `External.Ledger x y a d` (Alias29ExternalLedger) WITHOUT `reg`:
`pool : a+d <= 22400`, `hd : d <= 3200`, `mean : g.sumFee Load.linearFee <= 40000/10^6`, `hc : c.pooledCost + 2/10^16 <= d/10^6`, `nx`, `ny`, `localPrice`.
Why: the 2,752 route reads only `L.mean`, `L.hc`, `L.hd`, `L.nx`, `L.ny`, `L.localPrice` of its ledger (`Uniform2752FinalPClean` `scaled_avg`/`clean`/`short_mean`, `Uniform2752FinalPEarly` `early`,
and the windows built from them); the field `reg : g.sumFee Load.directFee + reserve <= a/10^6` is read only by the 2,754 machinery (`External.withMean`/`finish`/`complete`, `Ledger.base`/`fixed`/`weak`,
`Ledger.postedFixed`, `Uniform2754FinalClean`), which the 2,752 route does not call. So the 2,752 route is typed with `LedgerP` and no loose-fee bound is needed.
`External.Ledger.toP L` gives a `LedgerP` from any `External.Ledger`.
New module (no old counterpart); fields and opens as in `Alias29ExternalLedger`. Open inputs: none (a definition). Joint satisfiability: `Ledger.toP` of any ledger; the fields are inequalities between non-negative totals.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
open Census _root_.Alias29.Digest Batch
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail

structure LedgerP {B : Type} [Fintype B] {g : Load.Grid B} {c : Load.Charges}
    (x : Load.TableLaw g) (y : Load.HighLaw c) (a d : ℚ) : Prop where
  pool : a+d ≤ 22400
  hd : d ≤ 3200
  mean : g.sumFee Load.linearFee ≤ 40000/10^6
  hc : c.pooledCost + 2/10^16 ≤ d/10^6
  nx : ∀ k n b, 0 ≤ x.score k n b
  ny : ∀ k n b, 0 ≤ y.score k n b
  localPrice : ∀ k n b, regular k n b ≤ x.score k n b + y.score k n b

theorem Ledger.toP {B : Type} [Fintype B] {g : Load.Grid B} {c : Load.Charges}
    {x : Load.TableLaw g} {y : Load.HighLaw c} {a d : ℚ} (L : Ledger x y a d) : LedgerP x y a d :=
  ⟨L.pool, L.hd, L.mean, L.hc, L.nx, L.ny, L.localPrice⟩

#print axioms Ledger.toP
end
end Short2755.Primary.RootGame.Alias29.External

-- rss41004

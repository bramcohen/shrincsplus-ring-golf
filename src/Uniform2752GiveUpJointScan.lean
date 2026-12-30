import Uniform2752GiveUpJointLive
import Uniform2752FreshScan

/-!
# The 2,752 give-up bound with `fresh` on the scan route

(Since 29 Dec stated on `legacy2752`, the submission with the earlier `Signer.image`: its
inputs come from `Uniform2752ImageLiveInstance`, which is about that image.)

Statement. `gives_up_2752_of_scan`: for the item-17e `Inputs` and a scan set
`scan : Digest.Place → Stage → Set D`, the four `FreshScan` hypotheses `FootAvoidsScan`,
`ScanMissesBase`, `ScanMissesSeed` and `RowsCoverScan`, taken at the actual read sets (base
`liftSet D (baseSet lost)`, foot `liftSet D (footSet sk m visit p st)`, with
`D = signDomain legacy2752 sk m lost mark visit`), give
`Pr[good key ∧ no output] ≤ 1/2^395` for the 2,752 signer.

Proof: `FreshQuotes2.fresh_of_scan` gives `FreshVisitAvg … FreshRetry.ceiling` and
`JointLive.gives_up_2752` consumes it; the read sets are those of the instance by `rfl`
(`JointLive.gives_up_2752_sets`).

Why this route: at these sets `FootAvoidsFailed` is false for the natural foot and
`FootMissesBase` fails once a visit reads a key-event row (headers of `Uniform2752FreshScan` and
`Uniform2752FreshFromQuotes2`), so `fresh_of_quotes` and `fresh_of_weak` do not apply as stated.
All the inputs (`scan` and the four properties) need the visit model; none is proved here.
Jointly satisfiable: as in `Uniform2752FreshScan` (`scan := ∅` makes the first three trivial and
`RowsCoverScan` the four-row cover without premise), with the `Inputs` as in
`Uniform2752ImageLiveInstance`.
-/

namespace Uniform2752.GiveUp
namespace JointScan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleComp.EvalDist
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.U2752 Alias29.U2752.SignLoop Alias29.Images.StartupGuard
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.GiveUp.ImageAbstract (liftSet)
open Uniform2752.GiveUp.ImageLiveInstance (Inputs baseSet footSet)
open Uniform2752.GiveUp.FreshQuotes2 (FootAvoidsScan ScanMissesBase ScanMissesSeed RowsCoverScan)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

variable {Out : Type} {sk : SecretKey} {m : Message}
  {lost : OracleComp HashSpec Bool} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}

/-- The 2,752 give-up bound from the instance inputs and the scan-route hypotheses. -/
theorem gives_up_2752_of_scan (I : Inputs sk m lost mark visit)
    (scan : Digest.Place → Stage → Set (signDomain legacy2752 sk m lost mark visit))
    (hfoot : FootAvoidsScan (initialState legacy2752 .sign (sk,m)) mark visit lost
      (fun p st => liftSet (signDomain legacy2752 sk m lost mark visit) (footSet sk m visit p st))
      scan)
    (hbase : ScanMissesBase (initialState legacy2752 .sign (sk,m)) mark visit lost
      (liftSet (signDomain legacy2752 sk m lost mark visit) (baseSet lost)) scan)
    (hseed : ScanMissesSeed (initialState legacy2752 .sign (sk,m)) mark visit lost scan)
    (rows : RowsCoverScan (initialState legacy2752 .sign (sk,m)) mark visit lost
      (liftSet (signDomain legacy2752 sk m lost mark visit) (baseSet lost))
      (fun p st => liftSet (signDomain legacy2752 sk m lost mark visit) (footSet sk m visit p st))
      scan) :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent lost (legacy2752.run .sign (sk,m)))] ≤
        (1 : ENNReal) / 2^395 :=
  JointLive.gives_up_2752 I (FreshQuotes2.fresh_of_scan hfoot hbase hseed rows)

#print axioms gives_up_2752_of_scan
end
end JointScan
end Uniform2752.GiveUp

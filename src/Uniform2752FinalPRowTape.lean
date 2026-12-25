import Uniform2754FinalPReplay
import Uniform2754FinalPLocal
import Uniform2754FinalPSmall
import Uniform2754HeaderPForecast
import Uniform2754HeaderPScale
import Uniform2754DrawPScale
/-!
Statement and proofs; built by the lead before landing.

Restates, at any scan point `P : Alias29.U2754.DigestP.Point` (scan count `P.K = 29*P.h`), the header and tape facts of the
fixed-point modules:
* `Draw2754P.header_nn` (no statement of its own in the old files; it is the `header_nn` that `Uniform2754FinalPoint.lean:46`
  uses for the P header `Draw2754P.header P = ratio P * External.header`): `0 <= Draw2754P.header P k n H`.
* `Strong2754P.headers`, `Strong2754P.headers_ev` (old `Uniform2754FinalRow.lean:27-35`): the header tape
  `view P u adv q w (readHeader P ..)` and its bound by the batch over `Draw2754P.conditionalDraw P`, as `high_replay` in
  `Uniform2754FinalPReplay.lean`.
* `Strong2754P.path`, `Strong2754P.point` (old `Uniform2754FinalPoint.lean:30-60`): the tape maximum is bounded by
  `max c (sumAt (liftScore X P)/2^127) + (sumAt (liftScore Y P) + sumAt E)/2^127`, with `X := ordinary P ..`,
  `Y := high P ..`, `E := headers P ..`.

Constants that became functions of `P`: `Draw2754.ratio` (`Draw2754P.ratio P = P.K/4002`), `Draw2754.header`, `readHeader`,
`conditionalDraw`, `all_collected`, `liftScore` (now `liftScore x P`), `Spec` (`Spec P`), `view`, `ordinary`, `high`, `positive`,
`splitAt`, `fresh`, `Wide.Scan2754.Input` (`Wide.Scan2754P.Input`). The proofs are the old ones with only these renames.
Literals that are not functions of `K`: `2^40`, `2^127`, the bucket count `Place`, and the constant `Alt131.c`, as in the old
files; nothing else is introduced.

Named hypotheses: none beyond the structure arguments (`P`, the law `a`/`b` of `ordinary`/`high`, the specs `u`); in particular
no scan-range hypothesis `InScanH` is needed here, so no `K = 5713` corollary is required (every statement holds at every `P`,
including the one with `P.K = 5713`). No CandidateObligations item (1, 15) is touched.

Joint satisfiability: there are no hypotheses on the data, so any `P` with `P.K = 5713` (for example) gives an instance.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

theorem header_nn (P : _root_.Alias29.U2754.DigestP.Point) (k : Fin 3) (n : ℕ) (H : Bucket n) :
    0 ≤ header P k n H := by
  unfold header
  exact mul_nonneg (ratio_pos P).le (External.header_nn k n H)
#print axioms header_nn
end
end Short2755.Primary.RootGame.Alias29.Draw2754P

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct Reentry Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
variable (P : _root_.Alias29.U2754.DigestP.Point)
variable {K Msg : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
    (ν : Law K) (u : K → Spec P) (adv : K → Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "G" => (fun k => Spec.game (u k))
local notation "M" => (fun k => Spec.m (u k))
local notation "T" => (fun k => Wide.Scan2754P.Input.t (Spec.toInput (u k)))
local notation "I" => Space G adv q (2^40) w
local notation "R" => trial ν G adv q (2^40) w

def headers := view P u adv q w (fun k c H j => Draw2754P.readHeader P (M k) j c H)
theorem headers_ev (j : Place) : (R).tape.ev (headers P u adv q w j) ≤ ν.ev fun k =>
    batch (Draw2754P.conditionalDraw P (M k) (T k)) (Draw2754P.readHeader P (M k) j)
      (2^40+w.cap) (fun _ => 0) default := by
  rw [trial_ev]
  apply RootGame.mono
  intro k
  exact (Draw2754P.all_collected P (u k).m (u k).t (Draw2754P.readHeader P (M k) j) (u k).oth
    (adv k) q (2^40) w.cap).le

local notation "X" => ordinary P u adv q w actualLaw
local notation "Y" => high P u adv q w largeLaw
local notation "E" => headers P u adv q w
def path (i : I) :=
  let t := (sample (G i.1) (adv i.1) q (2^40) w).out i.2
  t.1 ++ t.2.1

theorem point (i : I) :
    (R).tape.mx i ≤ max Alt131.c (sumAt (Draw2754P.liftScore X P) i / 2^127) +
      (sumAt (Draw2754P.liftScore Y P) i + sumAt E i)/2^127 := by
  change price (u i.1).game (path P u adv q w i) ≤ _
  rw [fresh]
  have z := sum_le_sum (s:=univ) (fun j _ => splitAt (u i.1) j (path P u adv q w i))
  rw [←mul_sum,sum_add_distrib,sum_add_distrib] at z
  have py : 0 ≤ sumAt (Draw2754P.liftScore Y P) i :=
    sum_nonneg fun j _ => mul_nonneg (Draw2754P.ratio_pos P).le
      (positive (u i.1) largeLaw.score abovePos j (path P u adv q w i))
  have pe : 0 ≤ sumAt E i :=
    sum_nonneg fun j _ => positive (u i.1) (Draw2754P.header P)
      (fun k n b => Draw2754P.header_nn P k n b) j (path P u adv q w i)
  change 2^127 * (∑ j, score (u i.1) (path P u adv q w i) j) ≤
    sumAt (Draw2754P.liftScore X P) i + sumAt (Draw2754P.liftScore Y P) i + sumAt E i at z
  refine max_le ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))) ?_
  refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
  rw [←add_div,le_div_iff₀ (by positivity),mul_comm,←add_assoc]
  exact z
#print axioms headers_ev
#print axioms point
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P

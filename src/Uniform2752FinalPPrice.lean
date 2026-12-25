import Uniform2754FinalPPay
import Uniform2754FinalPReg
import Uniform2752FinalPScan
import Uniform2754FinalPSetOmit
import Uniform2754FinalPSetFlags
import Uniform2754FinalWeak

/-!
Statement and proofs; built by the lead before landing.

P-twins of three declarations that `Uniform2754FinalUsable` needs, all at a scan point
`P : Alias29.U2754.DigestP.Point` (scan count `P.K = 29*P.h`), as copies with renames:

* `price_main`  restates `Uniform2754FinalPay.lean:62` (`price_main`): `game a u` -> `game P a u`,
  `event` -> `event P`, `early` -> `early P` (Uniform2754FinalPSetFlags), `density` -> `density P`,
  `fresh` -> `fresh P` and `cost` -> `cost P` (Uniform2754FinalPPay), `density_mean`/`history` -> the P
  versions of Uniform2754FinalPSetFlags, `Draw2754.acceptance` -> `DigestP.acceptance P`.
* `choose`      restates `Uniform2754FinalPay.lean:76` (`choose`): uses `short P` (SetFlags), `reg P`
  (Uniform2754FinalPReg), `price_main P` and `tightCovered` (the latter is not scan dependent).
* `weakBill`    restates `Uniform2754FinalWitness.lean:25` (`Final2754.weakBill`): `Draw2754.acceptance`
  -> `DigestP.acceptance P`, `Wide.Scan2754.tries h t` -> `Wide.Scan2754P.tries P h t`, carry
  `t : DigestP.Carry P`. It is placed in `Wide.Scan2754P` (next to `tries`, `cost`, `charge`) and not in
  `Final2754P`, because everything it mentions (`usable`, `tries`, `cost`) is in the Scan2754P chain.
  `shortBill` (Witness:22) has no acceptance or ratio dependency (`q*Alt131.c + 20*average u (q+8) + 1/2^344`),
  so it is not twinned and `Final2754.shortBill` is used as is.

Constants that became functions of P: the acceptance (`DigestP.acceptance P`), the event, the game and
the early flags (`early P`), the scan success `tries P h t`. Literals that stay: `2^40`, `2^48`, `2^127`,
`Weak.Nmax`, `Alt131.c`, `earlyCharge` (a function of the set data only), `mean`, `tightTable`, `Sm.w`.

Named hypotheses: `price_main` takes `he : (sample (game P a u) adv q (2^40) w).law.ev (early P a u adv q w)
<= earlyCharge a q w` (the early-charge bound, discharged by `short P` for `q <= 2^48` and by `reg P` for
`q > 2^48`); `choose` takes only `hi : q <= 2^127`. No `InScanH`, `Ends`, ledger or `ValidAt` hypothesis is
used: none of the three declarations calls a lemma that needs the scan range. `weakBill` is a definition.

Joint satisfiability: `he` is proved inside `choose` from `short P`/`reg P`, which have no scan hypothesis,
so the statements are not vacuous at any `P`.

5713 status: `price_main`, `choose`, `weakBill` have no scan-range hypothesis, so no `_5713` corollary is
needed (the P statement at `P.K = 5713` is an instance); the only hypothesis `he` is (b) provided by `short P`
and `reg P` (landed modules Uniform2754FinalPSetFlags, Uniform2754FinalPReg). The scan-range hypothesis of the
consumer (`tries`, via `once P h t hK`, Uniform2752FinalPScan) is (b), landed, with `once_5713`.
-/

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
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
open Distinct
variable (P : _root_.Alias29.U2754.DigestP.Point) (a : SetData) {Msg : Type} [DecidableEq Msg]
  (u : Input P) (adv : Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "U" => sample (game P a u) adv q (2^40) w
open Coverage Credit Shared Grid.Join.CoverageSplit

open Final2754

variable [Fintype Msg]

theorem price_main (he : (U).law.ev (early P a u adv q w) ≤ earlyCharge a q w) :
    Pr[detBad (event P) | detGame (config (game P a u)) adv q (2^40)] ≤
      ENNReal.ofReal (cost P a q w : ℝ) := by
  refine (pay (game P a u) adv q (2^40) w).trans (ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr ?_))
  refine (RootGame.mono _ (g:=fun i =>
    q * (Alt131.c + _root_.Uniform2754.Calls.DigestP.acceptance P * density P a (history P a u adv q w i)) +
      early P a u adv q w i) ?_).trans ?_
  · intro i
    let z := history P a u adv q w i
    obtain ⟨l,b,_⟩ := rates (game P a u) z
    exact add_le_add ((PrefixMean.bounds ((by decide +kernel : 0 ≤ floorQ).trans l) b q).2.1.trans
      (mul_le_mul_of_nonneg_left (fresh P a u z) (Nat.cast_nonneg q))) le_rfl
  rw [RootGame.add,RootGame.mul,RootGame.add,RootGame.const,RootGame.mul,density_mean]
  exact add_le_add le_rfl he

theorem choose (hi : q ≤ 2^127) :
    ∃ w, (q > 2^48 → w ∈ tightTable ∧ w.lo ≤ q) ∧ 2^40+w.cap ≤ Weak.Nmax ∧
      Pr[detBad (event P) | detGame (config (game P a u)) adv q (2^40)] ≤
        ENNReal.ofReal (cost P a q w : ℝ) := by
  by_cases small : q ≤ 2^48
  · refine ⟨Sm.w, fun h => by omega, by decide +kernel, price_main _ _ _ _ _ _ ?_⟩
    rw [earlyCharge,if_pos small]
    exact short _ _ _ _ _ _ rfl small
  obtain ⟨z,hz,l,h⟩ := tightCovered q (by omega) hi
  have := (PrefixMean.numeric z hz).1
  exact ⟨z,fun _ => ⟨hz,l⟩,by unfold Weak.Nmax; omega,
    price_main _ _ _ _ _ _ (reg _ _ _ _ _ _ hz (by omega) h)⟩

def weakBill {f : Failures} (h : usable f) (q : ℕ) (w : Row)
    (t : _root_.Alias29.U2754.DigestP.Carry P) (n : ℕ) :=
  q*(Alt131.c + _root_.Uniform2754.Calls.DigestP.acceptance P * Wide.mean (Wide.data h) (2^40+w.cap))
    + Final2754.earlyCharge (Wide.data h) q w + (1-(tries P h t)^n)

#print axioms price_main
#print axioms choose
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P

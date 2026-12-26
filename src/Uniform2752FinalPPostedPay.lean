import Alias29ColumnStopped
import Uniform2752FinalPUsable

/-!
Statement and proofs; built by the lead before landing.

P-twin of `Uniform2754FinalPostedPay.lean`, at a scan point `P : Alias29.U2754.DigestP.Point`
(scan count `P.K = 29*P.h`), in namespace `Wide.Scan2754P`. Copies with renames:

* `postedPrice_main` restates PostedPay:27: `game a u` -> `game P a u`, `early` -> `early P`
  (Uniform2754FinalPSetFlags), `density`/`history` -> `density P`/`history P`, `fresh` -> `fresh P`,
  `cost` -> `cost P` (Uniform2754FinalPPay), `Draw2754.acceptance` -> `DigestP.acceptance P`,
  `density_mean` is the P version of SetFlags. `Stopped.posted`, `Stopped.posted_le`, `Stopped.bounds`,
  `RootGame.*`, `rates` are generic in the `Game` and are used as they are.
* `postedChoose`     restates PostedPay:42: `short P`, `reg P` (Uniform2754FinalPSetFlags / PReg),
  `tightCovered` and `PrefixMean.numeric` are as before (not scan dependent).
* `postedCharge`     restates PostedPay:54: `Stopped.posted (game P (data h) u) adv q +
  ENNReal.ofReal (1 - (tries P h u.t)^n)`, with `u : Input P`.
* `postedCharge_bound` restates PostedPay:57: conclusion `<= ENNReal.ofReal (weakBill P h q w u.t n)`
  (`weakBill` of Uniform2752FinalPPrice, in the same namespace).

Deviation from a pure rename: the unused `local notation "C"` of the old file is dropped. `local notation "U"`
is kept after `variable`, as in the old file and in Uniform2752FinalPPrice; it mentions only variables.

Constants that became functions of P: the acceptance, the game and event, the carry type, the early flags,
`tries P h t`, `cost P`, `weakBill P`. Literals that stay: `2^40`, `2^48`, `2^127`, `2^26`, `Weak.Nmax`,
`Alt131.c`, `earlyCharge`, `mean`, `tightTable`, `Sm.w`.

Named hypotheses: `postedPrice_main` takes `he : (U).law.ev (early P a u adv q w) <= earlyCharge a q w`
(discharged inside `postedChoose` by `short P` for `q <= 2^48` and `reg P` for `q > 2^48`);
`postedChoose` and `postedCharge_bound` take only `hi : q <= 2^127` (and `h : usable f`). No `InScanH`,
`Ends`, ledger, `ValidAt` or `ShortWeak` hypothesis: no lemma used needs the scan range; no
CandidateObligations item is involved.

Joint satisfiability: `he` is proved inside `postedChoose` from `short P`/`reg P`, and `hi` and `usable f`
are the old hypotheses with `P` arbitrary, so the statements are not vacuous.

5713 status: (a)/(b) no scan-range hypothesis, so no `_5713` corollary is needed (the statement at
`P.K = 5713` is an instance); `he` is (b) provided by landed `short P`, `reg P`. The consumer's scan-range
hypothesis enters only through `once P h t hK` (Uniform2752FinalPScan), (b) landed with `once_5713`.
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

theorem postedPrice_main (he : (U).law.ev (early P a u adv q w) ≤ earlyCharge a q w) :
    Stopped.posted (game P a u) adv q ≤
      ENNReal.ofReal (cost P a q w : ℝ) := by
  refine (Stopped.posted_le q (2^40) w (game P a u) adv (.inl rfl)).trans (ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr ?_))
  refine (RootGame.mono _ (g:=fun i =>
    q * (Alt131.c + _root_.Uniform2754.Calls.DigestP.acceptance P * density P a (history P a u adv q w i)) +
      early P a u adv q w i) ?_).trans ?_
  · intro i
    let z := history P a u adv q w i
    obtain ⟨l,b,_⟩ := rates (game P a u) z
    exact add_le_add ((Stopped.bounds l b q).2.trans
      (mul_le_mul_of_nonneg_left (fresh P a u z) (Nat.cast_nonneg q))) le_rfl
  rw [RootGame.add,RootGame.mul,RootGame.add,RootGame.const,RootGame.mul,density_mean]
  exact add_le_add le_rfl he

theorem postedChoose (hi : q ≤ 2^127) :
    ∃ w, (q > 2^48 → w ∈ tightTable ∧ w.lo ≤ q) ∧ 2^40+w.cap ≤ Weak.Nmax ∧
      Stopped.posted (game P a u) adv q ≤
        ENNReal.ofReal (cost P a q w : ℝ) := by
  by_cases small : q ≤ 2^48
  · refine ⟨Sm.w, fun h => by omega, by decide +kernel, postedPrice_main _ _ _ _ _ _ ?_⟩
    rw [earlyCharge,if_pos small]
    exact short _ _ _ _ _ _ rfl small
  obtain ⟨z,hz,l,h⟩ := tightCovered q (by omega) hi
  have := (PrefixMean.numeric z hz).1
  exact ⟨z,fun _ => ⟨hz,l⟩,by unfold Weak.Nmax; omega,
    postedPrice_main _ _ _ _ _ _ (reg _ _ _ _ _ _ hz (by omega) h)⟩
section
variable {f : Failures} (h : usable f) (n : ℕ)

def postedCharge := Stopped.posted (game P (data h) u) adv q +
      ENNReal.ofReal ((1-(tries P h u.t)^n : ℚ):ℝ)

theorem postedCharge_bound (hi : q ≤ 2^127) :
    ∃ w, (q > 2^48 → w ∈ tightTable ∧ w.lo ≤ q) ∧ 2^40+w.cap ≤ Weak.Nmax ∧
      postedCharge P u adv q h n ≤ ENNReal.ofReal (weakBill P h q w u.t n : ℝ) := by
  obtain ⟨w,row,cap,postedPaid⟩ := postedChoose P (data h) u adv q hi
  refine ⟨w,row,cap,(add_le_add postedPaid le_rfl).trans ?_⟩
  have m : 0 ≤ 1-(tries P h u.t)^n := sub_nonneg.mpr
    (pow_le_one₀ (nonnegative P h _ _ _ _) (atMostOne P h _ _ _ _))
  rw [←ENNReal.ofReal_add (Rat.cast_nonneg.mpr (cost_nn P u.t _ _ _))
    (Rat.cast_nonneg.mpr m),←Rat.cast_add]
  exact le_rfl
end

#print axioms postedPrice_main
#print axioms postedChoose
#print axioms postedCharge_bound
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P

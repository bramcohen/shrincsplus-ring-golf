import Uniform2752FinalPPrice
import Uniform2752FinalPScan

/-!
Statement and proofs; built by the lead before landing.

P-twin of `Uniform2754FinalUsable.lean`, at a scan point `P : Alias29.U2754.DigestP.Point`
(scan count `P.K = 29*P.h`), in namespace `Wide.Scan2754P` (the old file's namespace `Wide.Scan2754`
with `P` appended). Copies with renames:

* `atMostOne`  restates Usable:23 (`prob h t n s k <= 1`): `prob P h t n s k <= 1`.
* `cost_nn`    restates Usable:38: `0 <= cost P a q w`; `Draw2754.acceptance` -> `acceptance P`
  (nonnegativity by `acc_pos P` instead of `decide +kernel`, since it is no longer a literal),
  `avg_nn a t n` -> `avg_nn P a t n`.
* `charge`     restates Usable:51: `game (data h) u` -> `game P (data h) u`, `event` -> `event P`,
  `tries h u.t` -> `tries P h u.t`, with `u : Input P`.
* `charge_bound` restates Usable:54: `choose` and `weakBill` are the P twins of
  Uniform2752FinalPPrice (`choose P (data h) u adv q hi`, `weakBill P h q w u.t n`).

Constants that became functions of P: the acceptance, the game and event, the carry type, the scan
success `tries P h t`, `cost P`, `weakBill P`. Literals that stay: `2^40`, `2^48`, `2^127`, `2^26`,
`Weak.Nmax`, `Alt131.c`, `tightTable`.

Named hypotheses: only `hi : q <= 2^127` (as in the old file) and `h : usable f`. No `InScanH`, `Ends`,
ledger, `ValidAt` or `ShortWeak` hypothesis is used: none of the four statements calls a lemma that needs
the scan range (`nonnegative` and `atMostOne` hold for every `P`); no CandidateObligations item is involved.

Joint satisfiability: `hi` and `usable f` are the old hypotheses and `P` is arbitrary, so the statements
are not vacuous.

5713 status: no scan-range hypothesis, so no `_5713` corollary is needed (the statement at `P.K = 5713`
is an instance). Using it as a consumer, the scan-range hypothesis enters only through `once P h t hK`
(Uniform2752FinalPScan), which is (b) landed with `once_5713`.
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
open Final2754
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P (acc_pos)
open _root_.Uniform2754.Calls.DigestP (acceptance)

variable (P : _root_.Alias29.U2754.DigestP.Point) {f : Failures} (h : usable f)
  (t : _root_.Alias29.U2754.DigestP.Carry P)

theorem atMostOne (n : ℕ) (s : Cache) (k : ℕ) : prob P h t n s k ≤ 1 := by
  unfold prob
  induction n generalizing s k with
  | zero => rw [scan]; norm_num
  | succ n ih =>
    cases k with
    | zero => rw [scan]; norm_num
    | succ k =>
      rw [scan]
      apply Event.capMean
      intro x
      split
      · norm_num
      · rw [zero_add]; exact ih _ _

include t in
theorem cost_nn (a : SetData) (q : ℕ) (w : Row) : 0 ≤ cost P a q w := by
  have c : 0 ≤ Alt131.c := by decide +kernel
  have r : 0 ≤ acceptance P := (acc_pos P).le
  have m (n : ℕ) := avg_nn P a t n
  unfold cost earlyCharge
  refine add_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg c (mul_nonneg r (m _)))) ?_
  split
  · exact add_nonneg (mul_nonneg (by norm_num) (m _)) (by positivity)
  · exact add_nonneg (by positivity) (mul_nonneg (by positivity) (m _))

variable {Msg : Type} [DecidableEq Msg] [Fintype Msg] (u : Input P) (adv : Adv Salt Msg Answer)
  (q n : ℕ)

def charge := Pr[detBad (event P) | detGame (config (game P (data h) u)) adv q (2^40)] +
      ENNReal.ofReal ((1-(tries P h u.t)^n : ℚ):ℝ)

theorem charge_bound (hi : q ≤ 2^127) :
    ∃ w, (q > 2^48 → w ∈ tightTable ∧ w.lo ≤ q) ∧ 2^40+w.cap ≤ Weak.Nmax ∧
      charge P h u adv q n ≤ ENNReal.ofReal (Scan2754P.weakBill P h q w u.t n : ℝ) := by
  obtain ⟨w,row,cap,paid⟩ := Scan2754P.choose P (data h) u adv q hi
  refine ⟨w,row,cap,(add_le_add paid le_rfl).trans ?_⟩
  have m : 0 ≤ 1-(tries P h u.t)^n := sub_nonneg.mpr
    (pow_le_one₀ (nonnegative P h _ _ _ _) (atMostOne P h _ _ _ _))
  rw [←ENNReal.ofReal_add (Rat.cast_nonneg.mpr (cost_nn P u.t _ _ _))
    (Rat.cast_nonneg.mpr m),←Rat.cast_add]
  exact le_rfl

#print axioms atMostOne
#print axioms cost_nn
#print axioms charge_bound
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P

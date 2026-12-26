import Uniform2752FinalPDiagDischarge
import Uniform2752FinalPJoinedOffsetAdd
import Uniform2754HeaderPScale
import Uniform2752FinalPWindowSched
import MomentMean
import Alias29Conditional
import Alias29Totals
import Alias29ContactsBill

/-! Statement and proofs; built by the lead before landing.

Module 5 of the additive chain: `fromDrawsOffsetAdd3`, option (B) of the `additional` split. ADAPTED from `fromDrawsOffsetAdd2`
(Uniform2752FinalPDiagDischarge.lean, on main). Changes: (1) new hypothesis `hzero : forall k i b, (g.cell k i b).extra = fun _ => 0`
(every cell of `g` is an ORDINARY block, `extra = 0`), so `x` is the ordinary amounts only; (2) `diagL` loses its repair term:
`diagL : ratio P * tableCost quoteDiag <= (F*L)/10^6` (with `repairFee_zero`, `sumFee_repair_zero` the term `g.sumFee repairFee`
is 0 for such a grid); everything else, and the proof, are `fromDrawsOffsetAdd2` unchanged.

What `z` now contains. The `additional` (the common repair B_i at place i) is NOT in `x`: the caller proves `point` for the
ordinary `x` by `max(Alt131.c, A_i + B_i) <= max(Alt131.c, A_i) + B_i` (`A_i = (sum_j liftScore x P j i)/2^127`), so `z/2^127 +
other i` must dominate `B_i/2^127` pointwise; the scalar `z` is controlled by `hz : z <= r*reserve` and `reserve` is the repair share
of `regular`. `regular : ratio P * g.sumFee directFee + reserve <= a/10^6` has the SAME `a` as before: the repair part moved from
`g.sumFee directFee` (now the ordinary grid, no `extra`) to `reserve`, the total is unchanged. So `a`, `d`, `total`, `hd`,
`availableOff` are unchanged and the conclusion is that of `fromDrawsOffsetAdd`.

Named hypotheses and 5713 status: (a) as in `fromDrawsOffsetAdd2`; (b) consumer data `dOff`, `F`, `L`, `hzero`, `quoteDiag`, `mean`;
(c) open at K = 5713: `cellDiag` (per-cell `E[cut(width, X_ord)^2/(4 width)] <= quoteDiag`), `diagL` (84-cell check, 2,137 against
`F*L` = 5,480 for the candidate: `F` 28/100, `L` 19573), `hdb`, and the caller's `point` with the `additional` in `z`/`other` and
`reserve` containing it.

Joint satisfiability: `quoteDiag` := the cell mean of `ordDiag` (`cellDiag` is `le_rfl`), `F*L := 10^6 * ratio P * tableCost quoteDiag`,
`hzero` for a grid built from ordinary blocks; the rest as in `fromDrawsOffsetAdd`. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 100000

variable {B I K : Type} [Fintype B] [Fintype I] [Fintype K]

theorem repairFee_zero (p : _root_.Short2755.Primary.RootGame.Alias29.Block) (hz : p.extra = fun _ => 0) :
    repairFee p = 0 := by
  unfold repairFee
  show p.μ.ev p.extra = 0
  rw [hz]
  simp [Law.ev]

theorem sumFee_repair_zero {B : Type} [Fintype B] (g : Load.Grid B)
    (hzero : ∀ k i b, (g.cell k i b).extra = fun _ => 0) : g.sumFee repairFee = 0 := by
  rw [sumFee_split]
  have e : (fun k i => (g.dist k i).ev fun b => repairFee (g.cell k i b)) = fun _ _ => (0:ℚ) := by
    funext k i
    have hr : ∀ b, repairFee (g.cell k i b) = 0 := fun b => repairFee_zero _ (hzero k i b)
    simp [Law.ev, hr]
  rw [e]
  simp [Reentry.tableCost]

/-- `fromDrawsOffsetAdd2` for the ordinary amounts only (every cell has `extra = 0`): the repair term of `diagL` is zero. -/
theorem fromDrawsOffsetAdd3 (P : _root_.Alias29.U2754.DigestP.Point) (cap heavy lin dOff F L : ℚ)
    {q : ℕ} (t : Trial I q) {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG)
    (x : Place → I → ℚ) {a d : ℚ} (total : a+d ≤ cap) (hd : d ≤ heavy)
    (hdPos : 0 < dOff) (hdb : dOff ≤ cutoff P)
    (nn : ∀ j i, 0 ≤ x j i) (ν : Law K) (m : K → Mask (Fin 512))
    (g : Load.Grid B) (localLaw : Load.TableLaw g)
    (carry : K → _root_.Alias29.U2754.DigestP.Carry P)
    (ordinary : replay P localLaw w ν m t.tape.toLaw x carry)
    (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : ∀ k i, (g.dist k i).ev (fun b => ordDiag (g.cell k i b)) ≤ quoteDiag k i)
    (hzero : ∀ k i b, (g.cell k i b).extra = fun _ => 0)
    (diagL : ratio P * Reentry.tableCost quoteDiag ≤ (F*L)/10^6)
    (mean : ratio P*g.sumFee Load.linearFee ≤ lin/10^6)
    (other : I → ℚ) (z reserve : ℚ) (hz : z ≤ r*reserve)
    (point : ∀ i, t.tape.mx i ≤ max Alt131.c ((∑ j, liftScore x P j i)/2^127) + z/2^127 + other i)
    (regular : ratio P*g.sumFee Load.directFee + reserve ≤ a/10^6)
    (c : Load.Charges) (high : ratio P*(c.pooledCost + 2/10^16) ≤ d/10^6)
    (big : Load.HighLaw c) (y : Place → I → ℚ)
    (large : ∀ j, t.tape.toLaw.ev (y j) ≤ ν.ev fun k =>
      batch (conditionalDraw P (m k) (carry k)) (big.readAt m k j)
        (2^40+w.cap) (fun _ => 0) default)
    (excess : t.tape.ev other ≤ t.tape.ev (sumAt (liftScore y P))/2^127 + Cap.F w)
    (he : t.tape.ev (terminalCost t.count.n w t.earlyScore) ≤ q*PrefixMean.fee w)
    (p : ℚ) (pay : p ≤ t.tape.cost q + t.tape.ev (terminalCost t.count.n w t.earlyScore)) :
    t.tape.ev t.tape.mx ≤ Alt131.c + availableOff P dOff F L cap heavy lin w r/2^127 :=
  fromDrawsOffsetAdd2 P cap heavy lin dOff F L t h low edge x total hd hdPos hdb nn ν m g localLaw carry ordinary
    quoteDiag cellDiag (by rw [sumFee_repair_zero g hzero, add_zero]; exact diagL) mean other z reserve hz point regular
    c high big y large excess he p pay

#print axioms repairFee_zero
#print axioms sumFee_repair_zero
#print axioms fromDrawsOffsetAdd3
end
end Short2755.Primary.RootGame.Alias29.Draw2754P

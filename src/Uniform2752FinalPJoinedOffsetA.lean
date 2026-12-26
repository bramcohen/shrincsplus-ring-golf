import Uniform2752FinalPFromDrawsOffsetA
import Uniform2752FinalPJoinedOffsetAdd
import Uniform2752FinalPFunded
import Uniform2752FinalPWindowOffset
import Uniform2752FinalPWindowSched
import Uniform2754HeaderPScale
import Uniform2754HeaderPForecast
import Uniform2754DrawPReplay
import Alias29Physical
import Alias29ExternalFees

/-! Statement and proofs; built by the lead before landing.

Fix (A), module 2. ADAPTED from `joinedOffsetAdd3` (Uniform2752FinalPJoinedOffsetAdd3.lean, on main), calling `fromDrawsOffsetA`
(Uniform2752FinalPFromDrawsOffsetA.lean) where the old proof called `fromDrawsOffsetAdd3`. Namespace `Short2755.Primary.RootGame.Alias29.Draw2754P`,
scan point `P : DigestP.Point` (`P.K = 29*P.h`). Imports: `FromDrawsOffsetA` plus the imports of `JoinedOffsetAdd` other than `FromDrawsAdd3`
and the Add chain (`JoinedOffset`, `WindowOffsetAdd`, `JoinedOffsetAdd` itself are not imported).

Changes against `joinedOffsetAdd3`: the hypothesis `hzero` is removed; the call passes `quoteDiag cellDiag diagL` (no `hzero`). Everything else
(`R`, `R0`, `hF`, `hdr`, `point`, `regular`, `he`, `pay`) and the conclusion `t.tape.ev t.tape.mx <= Alt131.c + availableOff P dOff F L cap heavy lin w r/2^127`
are unchanged, and the proof is that of `joinedOffsetAdd3` (the reserve `R` is passed as `z` and `reserve`, as before).

Constants that became functions of `P`: as in `joinedOffsetAdd3`. Literals unchanged: `380688`, `2^40`, `2^127`, `10^6`, `2/10^16`, `512`, `Alt131.c`,
the nine rows; `cap heavy lin` stay parameters.

Named hypotheses and 5713 status (none is acceptance-interval item 1 or 15): (a) `total`, `hd`, `1 <= r` from `windowRows`; (b) consumer data `dOff`,
`F`, `L`, `R`, `R0`, `hdPos`, `quoteDiag`, `mean`, `regular`, `high`; (c) open at K = 5713: `cellDiag` and `diagL` (84-cell check, 2,137 against `F*L` = 5,480
for the candidate `F` 28/100, `L` 19573), `hdb : dOff <= cutoff P`, the header forecast `hF`.

Joint satisfiability: works on the ACTUAL grid, with no ordinary-only-grid obligation and no repair term (Fix (A): clip at `w0 = dOff/ratio P`): `quoteDiag` := the cell mean
of `ordDiag` (`cellDiag` is `le_rfl`), `F*L := 10^6 * ratio P * tableCost quoteDiag` (`diagL` is `le_rfl`), `dOff = cutoff P`; the rest as in `joinedOffsetAdd3`. -/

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

theorem joinedOffsetA (P : _root_.Alias29.U2754.DigestP.Point) (cap heavy lin dOff F L R : ℚ)
    (R0 : 0 ≤ R)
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
    (diagL : ratio P * Reentry.tableCost quoteDiag ≤ (F*L)/10^6)
    (mean : ratio P*g.sumFee Load.linearFee ≤ lin/10^6)
    (regular : ratio P*g.sumFee Load.directFee + R ≤ a/10^6)
    (c : Load.Charges) (high : ratio P*(c.pooledCost + 2/10^16) ≤ d/10^6)
    (big : Load.HighLaw c) (y : Place → I → ℚ)
    (large : ∀ j, t.tape.toLaw.ev (y j) ≤ ν.ev fun k =>
      batch (conditionalDraw P (m k) (carry k)) (big.readAt m k j)
        (2^40+w.cap) (fun _ => 0) default)
    (e : Place → I → ℚ)
    (hF : ∀ y' : Place → I → ℚ, (∀ j, t.tape.ev (y' j) ≤ ν.ev fun k =>
        batch (conditionalDraw P (m k) (carry k)) (readHeader P (m k) j)
          (2^40+w.cap) (fun _ => 0) default) → t.tape.ev (sumAt y') ≤ R)
    (hdr : ∀ j, t.tape.ev (e j) ≤ ν.ev fun k =>
      batch (conditionalDraw P (m k) (carry k)) (readHeader P (m k) j)
        (2^40+w.cap) (fun _ => 0) default)
    (point : ∀ i, t.tape.mx i ≤ max Alt131.c (sumAt (liftScore x P) i / 2^127) +
      (sumAt (liftScore y P) i + sumAt e i)/2^127)
    (he : t.tape.ev (terminalCost t.count.n w t.earlyScore) ≤ q*PrefixMean.fee w)
    (p : ℚ) (pay : p ≤ t.tape.cost q + t.tape.ev (terminalCost t.count.n w t.earlyScore)) :
    t.tape.ev t.tape.mx ≤ Alt131.c + availableOff P dOff F L cap heavy lin w r/2^127 := by
  have hw : w ∈ tightTable := by
    change w ∈ AllRows.rows.map Prod.fst
    exact List.mem_map.mpr ⟨(w,r),h,rfl⟩
  let other := fun i => (sumAt (liftScore y P) i + sumAt e i - R)/2^127
  refine fromDrawsOffsetA P cap heavy lin dOff F L t h low edge x total hd hdPos hdb nn ν m g localLaw carry ordinary
    quoteDiag cellDiag diagL mean other
    R R (le_mul_of_one_le_left R0 (windowRows w r h).1)
    ?_ regular c high big y large ?_ he p pay
  · intro i
    refine (point i).trans_eq ?_
    unfold other sumAt
    ring
  have b : t.tape.ev (sumAt e) ≤ R := hF e hdr
  unfold other
  rw [RootGame.div,RootGame.sub,RootGame.add,RootGame.const]
  linarith only [b,External.fire_nonneg w hw]

#print axioms joinedOffsetA
end
end Short2755.Primary.RootGame.Alias29.Draw2754P

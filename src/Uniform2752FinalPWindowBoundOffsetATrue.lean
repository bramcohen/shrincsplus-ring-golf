import Alias29ExternalFees
import Alias29Physical
import Uniform2752FinalPFunded
import Uniform2752FinalPFundedOffset
import Uniform2752FinalPWindow
import Uniform2752FinalPWindowOffset
import Uniform2752FinalPWindowSched
import Uniform2754DrawPReplay
import Uniform2754HeaderPForecast
import Uniform2754HeaderPScale
import Uniform2752FinalPJoinedOffsetATrue

/-! Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752FinalPWindowBoundOffsetA.lean` (on main): `Window.boundOffA`. Changes: it calls `joinedOffsetAT` (Uniform2752FinalPJoinedOffsetATrue) in place of
`joinedOffsetA`, and the hypothesis `regular` is `ratio P*u.g.sumFee trueDirectFee + R <= a/10^6` in place of `ratio P*u.g.sumFee Load.directFee + R <= a/10^6`
(the landed statement that used `Load.directFee`); the new theorem is `Window.boundOffAT`. Everything else (hypotheses, conclusion `p <= allowanceAt q`, proof) is unchanged.
The landed `regular` implies this one (`trueDirectFee_le`). Open inputs and joint satisfiability as in `Window.boundOffA`.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch Reentry
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 100000
open CellChoice.Build
open scoped ENNReal

theorem Window.boundOffAT {B I K : Type} [Fintype B] [Fintype I] [Fintype K] {q : ℕ} {p : ℚ}
    (P : _root_.Alias29.U2754.DigestP.Point) (D F : Row → ℚ) (L cap heavy lin R : ℚ)
    (hv : FundedOff.ValidAtOff P D F L cap heavy lin) (R0 : 0 ≤ R)
    (u : Window P B I K q p) (low : 380688 ≤ q) {a d : ℚ} (total : a+d ≤ cap) (hd : d ≤ heavy)
    (hdPos : 0 < D u.row) (hdb : D u.row ≤ cutoff P)
    (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : ∀ k i, (u.g.dist k i).ev (fun b => ordDiag (u.g.cell k i b)) ≤ quoteDiag k i)
    (diagL : ratio P * Reentry.tableCost quoteDiag ≤ (F u.row*L)/10^6)
    (mean : ratio P*u.g.sumFee Load.linearFee ≤ lin/10^6)
    (regular : ratio P*u.g.sumFee trueDirectFee + R ≤ a/10^6)
    (high : ratio P*(u.c.pooledCost + 2/10^16) ≤ d/10^6)
    (hF : ∀ y' : Place → I → ℚ, (∀ j, u.trial.tape.ev (y' j) ≤ u.ν.ev fun k =>
        batch (conditionalDraw P (u.m k) (u.carry k)) (readHeader P (u.m k) j)
          (2^40+u.row.cap) (fun _ => 0) default) → u.trial.tape.ev (sumAt y') ≤ R) :
    p ≤ allowanceAt q := by
  rw [allowanceAt,if_pos (by omega : 100 ≤ q)]
  exact (ceilingIff _ _).mpr (CellChoice.PrefixP.funded2754Off P D F L cap heavy lin hv u.trial u.row u.rate
    u.entry low u.edge
    (joinedOffsetAT P cap heavy lin (D u.row) (F u.row) L R R0 u.trial u.entry low u.edge u.x total hd hdPos hdb
      u.nn u.ν u.m u.g u.localLaw u.carry u.ordinary quoteDiag cellDiag diagL mean regular u.c high u.big u.y u.large u.e hF u.hdr u.point
      u.early p u.pay)
    u.early p u.pay)

#print axioms Window.boundOffAT
end
end Short2755.Primary.RootGame.Alias29.Draw2754P

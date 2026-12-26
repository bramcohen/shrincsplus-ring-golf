import Uniform2752FinalPJoinedOffsetAdd3
import Uniform2752FinalPWindowBoundOffsetAdd

/-! Statement and proofs; built by the lead before landing.

Module 7 of the additive chain. ADAPTED from `Window.boundOffAdd` (Uniform2752FinalPWindowBoundOffsetAdd.lean, on main), calling
`joinedOffsetAdd3` (Uniform2752FinalPJoinedOffsetAdd3.lean) where the old proof called `joinedOffsetAdd`. Namespace
`Short2755.Primary.RootGame.Alias29.Draw2754P`, scan point `P : DigestP.Point` (`P.K = 29*P.h`).

Changes against `Window.boundOffAdd`: the per-window `hA` is replaced by the table hypotheses of `fromDrawsOffsetAdd3` for the window `u`,
whose grid is `u.g` and whose row scalar is `F u.row`: `quoteDiag : Fin 3 -> Fin 28 -> Q`, `cellDiag : forall k i, (u.g.dist k i).ev
(fun b => ordDiag (u.g.cell k i b)) <= quoteDiag k i`, `hzero : forall k i b, (u.g.cell k i b).extra = fun _ => 0`,
`diagL : ratio P * Reentry.tableCost quoteDiag <= (F u.row*L)/10^6` (no repair term). Here `u` is a single window, so they are plain
arguments (not quantified). The call `joinedOffsetAdd ... hA ...` becomes `joinedOffsetAdd3 ... u.g ... quoteDiag cellDiag hzero diagL ...`.
`hv`, `R0`, `low`, `total`, `hd`, `hdPos`, `hdb`, `mean`, `regular`, `high`, `hF` and the conclusion `p <= allowanceAt q` are unchanged;
`funded2754Off` and `ceilingIff` are used as before.

Constants that became functions of `P`: as in `Window.boundOffAdd`. Literals unchanged: `380688`, `2^40`, `2^127`, `10^6`, `2/10^16`, `512`,
`Alt131.c`, the nine rows; `cap heavy lin` stay parameters.

Named hypotheses and 5713 status (none is acceptance-interval item 1 or 15): (a) `total`, `hd`, `mean`, `regular`, `high`, `low`, `R0`;
(b) data supplied by the consumer: `D`, `F`, `L`, `hdPos`, `quoteDiag`, `hzero`; (c) open at K = 5713: `hv` (numeric nine-row check),
`hdb`, the header forecast `hF`, `cellDiag` and `diagL` (84-cell check, 2,137 against `F*L` = 5,480 for `F` 28/100, `L` 19573).

Joint satisfiability: `D w = cutoff P`, `quoteDiag` := the cell mean of `ordDiag` (`cellDiag` is `le_rfl`), `F u.row*L := 10^6*ratio P*tableCost
quoteDiag`, `hzero` for a grid of ordinary blocks; `hv` as for `Window.boundOffAdd`.
`hzero` makes the statement about an ORDINARY-ONLY grid (every cell has `extra = 0`), so the caller must also carry (or build) that grid, and
supply the pointwise split of the additional into the reserve: `max(Alt131.c, A_i + B_i) <= max(Alt131.c, A_i) + B_i` with
`A_i = (sum_j liftScore x P j i)/2^127`, then `B_i/2^127 <= z/2^127 + other i`, `z <= r*reserve`, and `reserve` inside the `a` of `regular`
(`ratio P*g.sumFee directFee + reserve <= a/10^6`). -/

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

theorem Window.boundOffAdd3 {B I K : Type} [Fintype B] [Fintype I] [Fintype K] {q : ℕ} {p : ℚ}
    (P : _root_.Alias29.U2754.DigestP.Point) (D F : Row → ℚ) (L cap heavy lin R : ℚ)
    (hv : FundedOff.ValidAtOff P D F L cap heavy lin) (R0 : 0 ≤ R)
    (u : Window P B I K q p) (low : 380688 ≤ q) {a d : ℚ} (total : a+d ≤ cap) (hd : d ≤ heavy)
    (hdPos : 0 < D u.row) (hdb : D u.row ≤ cutoff P)
    (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : ∀ k i, (u.g.dist k i).ev (fun b => ordDiag (u.g.cell k i b)) ≤ quoteDiag k i)
    (hzero : ∀ k i b, (u.g.cell k i b).extra = fun _ => 0)
    (diagL : ratio P * Reentry.tableCost quoteDiag ≤ (F u.row*L)/10^6)
    (mean : ratio P*u.g.sumFee Load.linearFee ≤ lin/10^6)
    (regular : ratio P*u.g.sumFee Load.directFee + R ≤ a/10^6)
    (high : ratio P*(u.c.pooledCost + 2/10^16) ≤ d/10^6)
    (hF : ∀ y' : Place → I → ℚ, (∀ j, u.trial.tape.ev (y' j) ≤ u.ν.ev fun k =>
        batch (conditionalDraw P (u.m k) (u.carry k)) (readHeader P (u.m k) j)
          (2^40+u.row.cap) (fun _ => 0) default) → u.trial.tape.ev (sumAt y') ≤ R) :
    p ≤ allowanceAt q := by
  rw [allowanceAt,if_pos (by omega : 100 ≤ q)]
  exact (ceilingIff _ _).mpr (CellChoice.PrefixP.funded2754Off P D F L cap heavy lin hv u.trial u.row u.rate
    u.entry low u.edge
    (joinedOffsetAdd3 P cap heavy lin (D u.row) (F u.row) L R R0 u.trial u.entry low u.edge u.x total hd hdPos hdb
      u.nn u.ν u.m u.g u.localLaw u.carry u.ordinary quoteDiag cellDiag hzero diagL mean regular u.c high u.big u.y u.large u.e hF u.hdr u.point
      u.early p u.pay)
    u.early p u.pay)

#print axioms Window.boundOffAdd3
end
end Short2755.Primary.RootGame.Alias29.Draw2754P

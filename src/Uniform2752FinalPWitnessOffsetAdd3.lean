import Uniform2752FinalPWitness
import Uniform2752FinalPWindowBoundOffsetAdd3
import Uniform2752FinalPWitnessOffsetAdd
/-!
Statement and proofs; built by the lead before landing.

Adapted from `witnessedOffAdd` (Uniform2752FinalPWitnessOffsetAdd.lean, on main; itself from `witnessedOff`). Namespace `Strong2754P`.
`shortBill`, `Witness`, `witnessed` are imported, not restated. `witnessedOffAdd3` is `witnessedOffAdd` with the window branch calling
`Draw2754P.Window.boundOffAdd3` (Uniform2752FinalPWindowBoundOffsetAdd3.lean) instead of `Window.boundOffAdd`.

Changes against `witnessedOffAdd`: the per-window `hA` is replaced by the table hypotheses of `fromDrawsOffsetAdd3`, per window `u` (every
window with `380688 <= Q-2`, grid `u.g`, `F := Fo`, same quantification as `hdPos`/`mean`): `quoteDiag : forall {p} (u : Window P G I J (Q-2) p),
Fin 3 -> Fin 28 -> Q` (a function of the window, since the table depends on `u.g`), then
`cellDiag : forall {p} u, 380688 <= Q-2 -> forall k i, (u.g.dist k i).ev (fun b => ordDiag (u.g.cell k i b)) <= quoteDiag u k i`,
`hzero : forall {p} u, 380688 <= Q-2 -> forall k i b, (u.g.cell k i b).extra = fun _ => 0`,
`diagL : forall {p} u, 380688 <= Q-2 -> ratio P * Reentry.tableCost (quoteDiag u) <= (Fo u.row*L)/10^6` (no repair term). The window
call passes `(quoteDiag w) (cellDiag w large) (hzero w large) (diagL w large)`. All other hypotheses and the conclusion
`actual <= ENNReal.ofReal (Q*(1/2^127))` are those of `witnessedOffAdd`; the proof is unchanged except for the window call.

Constants that became functions of `P`, and literals that stay: as in `witnessedOffAdd` and `Window.boundOffAdd3`.

Named hypotheses and 5713 status (none beyond items 1 and 15 is an acceptance-interval item):
(a) none new;
(b) `hE : MeanCapEnds H` (`meanCapEnds_5713`), `hS : EndSmaller H` (`end_smaller_5713`), `hK : InScanH H P` (acceptance interval,
    CandidateObligations items 1 and 15, `InScan5713`), `D`, `Fo`, `L`, `hdPos`, `quoteDiag`, `hzero` (data supplied by the consumer);
(c) open numeric items: `hv`, `hdb`, `hF`, `cellDiag`, `diagL` (84-cell check, 2,137 against `F*L` = 5,480 for `F` 28/100, `L` 19573;
    no repair term: `hzero` makes `g.sumFee repairFee = 0`), `Lg` (ledger), `F : ShortWeak P d B`, `total`, `hd`, `mean`, `regular`, `high`.
No `_5713` corollary is stated: the (c) items are not discharged by existing `_5713` lemmas.

Joint satisfiability: `D w = cutoff P`, `quoteDiag u` := the cell mean of `ordDiag` on `u.g` (`cellDiag` is `le_rfl`), `Fo u.row*L :=
10^6*ratio P*tableCost (quoteDiag u)`, `hzero` for grids of ordinary blocks; `hv` as for `witnessedOffAdd`; the rest are the hypotheses of `witnessed`.
`hzero` makes the statement about an ORDINARY-ONLY grid (every cell has `extra = 0`), so the caller must also carry (or build) that grid, and
supply the pointwise split of the additional into the reserve: `max(Alt131.c, A_i + B_i) <= max(Alt131.c, A_i) + B_i` with
`A_i = (sum_j liftScore x P j i)/2^127`, then `B_i/2^127 <= z/2^127 + other i`, `z <= r*reserve`, and `reserve` inside the `a` of `regular`
(`ratio P*g.sumFee directFee + reserve <= a/10^6`).
-/
set_option autoImplicit false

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
open Final2754P.Interval

variable {K : Type} (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)

theorem witnessedOffAdd3 (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} (hE : MeanCapEnds H) (hS : EndSmaller H)
    (hK : InScanH H P) {aL dL : ℚ} (Lg : External.Ledger actualLaw largeLaw aL dL)
    {d B : ℚ} (F : Final2754P.ShortWeak P d B)
    (D Fo : Row → ℚ) (L cap heavy lin R : ℚ) (hv : Draw2754P.FundedOff.ValidAtOff P D Fo L cap heavy lin) (R0 : 0 ≤ R)
    {a dd : ℚ} (total : a+dd ≤ cap) (hd : dd ≤ heavy)
    {G I J : Type} [Fintype G] [Fintype I] [Fintype J]
    (hdPos : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 → 0 < D u.row)
    (hdb : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 → D u.row ≤ Draw2754P.cutoff P)
    (quoteDiag : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), Fin 3 → Fin 28 → ℚ)
    (cellDiag : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 →
      ∀ k i, (u.g.dist k i).ev (fun b => Draw2754P.ordDiag (u.g.cell k i b)) ≤ quoteDiag u k i)
    (hzero : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 →
      ∀ k i b, (u.g.cell k i b).extra = fun _ => 0)
    (diagL : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio P * Reentry.tableCost (quoteDiag u) ≤ (Fo u.row*L)/10^6)
    (mean : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio P*u.g.sumFee Load.linearFee ≤ lin/10^6)
    (regular : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio P*u.g.sumFee Load.directFee + R ≤ a/10^6)
    (high : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio P*(u.c.pooledCost + 2/10^16) ≤ dd/10^6)
    (hF : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 →
      ∀ y' : Place → I → ℚ, (∀ j, u.trial.tape.ev (y' j) ≤ u.ν.ev fun k =>
        batch (Draw2754P.conditionalDraw P (u.m k) (u.carry k)) (Draw2754P.readHeader P (u.m k) j)
          (2^40+u.row.cap) (fun _ => 0) default) → u.trial.tape.ev (sumAt y') ≤ R)
    (low : 3 ≤ Q) (e : Witness keys fail pay Q actual P d G I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  apply Final2754.mixed_horizon keys fail pay Q low e.law _ _ e.unit actual e.bridge
  · intro k hk
    by_cases large : 380688 ≤ Q-2
    · obtain ⟨p,hp,⟨w⟩⟩ := e.window k hk large
      exact hp.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr
        (Draw2754P.Window.boundOffAdd3 P D Fo L cap heavy lin R hv R0 w large total hd (hdPos w large) (hdb w large)
          (quoteDiag w) (cellDiag w large) (hzero w large) (diagL w large) (mean w large) (regular w large) (high w large) (hF w large))))
    · obtain ⟨u,hu⟩ := e.short k hk (by omega)
      have m := Final2754P.short_price P F oneKey (fun _ => u) (Q-2) (by omega) (by omega)
        (short_mean hE P hK Lg oneKey (fun _ => u))
      unfold Sm.avg at m
      rw [RootGame.const] at m
      exact hu.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr m))
  · intro k hk h
    obtain ⟨w,t,n,hw,size,hn,paid⟩ := e.weak k hk h
    have b : WeakCase P (Q-2) (pay k) :=
      ⟨Wide.data h, clean hE P hK Lg, w, hw, size, _, Wide.Scan2754P.once P h t hK, n, hn, paid⟩
    exact WeakCase.bound P hS hK F b (by omega)

#print axioms witnessedOffAdd3
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P

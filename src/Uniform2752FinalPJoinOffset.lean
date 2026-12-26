import Uniform2752FinalPJoin
import Uniform2752FinalPWindowBoundOffset
/-!
Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752FinalPJoin.lean` (`assemble`, on main), the scan-point twin of `Uniform2754FinalJoin.lean:60-74`.
No old counterpart exists for the offset: the offset design is new. Namespace `Strong2754P`, scan point
`P : Alias29.U2754.DigestP.Point` (`P.K = 29*P.h`).

`assembleOff` is `assemble` with `Draw2754P.Window.boundOff` (Uniform2752FinalPWindowBoundOffset) called in place of
`Draw2754P.Window.bound`. `Evidence`, `WeakCase`, `WeakCase.bound`, `Short` are imported from `Uniform2752FinalPJoin`, not restated.
Changes against `assemble`: new data `D Fo : Row -> Q` and `L : Q` (`Fo` is the `F` of `boundOff`; here `F` is already the
`ShortWeak` data of `assemble`); `hv : Draw2754P.FundedOff.ValidAtOff P D Fo L cap heavy lin` replaces
`hv : Draw2754P.Funded.ValidAt P cap heavy lin`; new per-window hypotheses, quantified over every window `u` with `380688 <= Q-2`
like `mean`, `regular`, `high`, `hF`: `hdPos : 0 < D u.row`, `hdb : D u.row <= cutoff P`, `hf0 : 0 <= Fo u.row`, `hF'` (as in
`boundOff`, with `u.row`, `u.x`) and `billL : ratio P*u.g.sumFee Load.directFee <= L/10^6`. Conclusion unchanged:
`actual <= ENNReal.ofReal (Q*(1/2^127))` for `3 <= Q`. The proof is that of `assemble` with the `Window.bound` call replaced by
`Window.boundOff P D Fo L cap heavy lin R hv R0 w large total hd (hdPos w large) (hdb w large) (hf0 w large) (hF' w large)
(mean w large) (regular w large) (billL w large) (high w large) (hF w large)`.

Constants that became functions of `P`, and literals that stay: as in `assemble` and `Window.boundOff`; `cap heavy lin` stay parameters.

Named hypotheses and 5713 status:
(a) none new;
(b) `hS : EndSmaller H` (`end_smaller_5713`), `hK : InScanH H P` (acceptance interval, CandidateObligations items 1 and 15,
    `InScan5713`), `hv` (now provable at 5713 as `validAtOff_point2752`, module B), `D`, `Fo`, `L` (data supplied by the consumer),
    `hdPos`, `hf0` (follow from the chosen `D`, `Fo`);
(c) open numeric items: `F : ShortWeak P d B`, `total`, `hd`, `mean`, `regular`, `high`, `billL` (ledger inequalities), `hdb`, `hF'`
    (per-window measure inequalities) and the header forecast `hF`.
No `_5713` corollary is stated: the (c) items are not discharged by existing `_5713` lemmas.

Joint satisfiability: `D w = cutoff P`, `Fo w = 0`, `L = 10^6*(ratio P*u.g.sumFee Load.directFee)` make `hdPos`, `hdb`, `hf0`, `billL`
hold and turn `hF'` into `0 <= ev(Moment.rest ..)`, and `hv` then reduces to `Funded.ValidAt P cap heavy lin`, which holds at `K = 4379`
with `cap = 22451`, `heavy = 3200`, `lin = 40000`; the rest are the hypotheses of `assemble`.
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

theorem assembleOff (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} (hS : EndSmaller H) (hK : InScanH H P)
    {d B : ℚ} (F : Final2754P.ShortWeak P d B)
    (D Fo : Row → ℚ) (L cap heavy lin R : ℚ) (hv : Draw2754P.FundedOff.ValidAtOff P D Fo L cap heavy lin) (R0 : 0 ≤ R)
    {a dd : ℚ} (total : a+dd ≤ cap) (hd : dd ≤ heavy)
    {G I J : Type} [Fintype G] [Fintype I] [Fintype J]
    (hdPos : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 → 0 < D u.row)
    (hdb : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 → D u.row ≤ Draw2754P.cutoff P)
    (hf0 : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 → 0 ≤ Fo u.row)
    (hF' : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 →
      (1 - Fo u.row)*(u.trial.tape.ev (Moment.bill (Draw2754P.cutoff P) (Draw2754P.liftScore u.x P)))/2^127 ≤
      u.trial.tape.ev (Moment.rest (Draw2754P.cutoff P) (Draw2754P.liftScore u.x P)))
    (mean : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio P*u.g.sumFee Load.linearFee ≤ lin/10^6)
    (regular : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio P*u.g.sumFee Load.directFee + R ≤ a/10^6)
    (billL : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio P*u.g.sumFee Load.directFee ≤ L/10^6)
    (high : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio P*(u.c.pooledCost + 2/10^16) ≤ dd/10^6)
    (hF : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 →
      ∀ y' : Place → I → ℚ, (∀ j, u.trial.tape.ev (y' j) ≤ u.ν.ev fun k =>
        batch (Draw2754P.conditionalDraw P (u.m k) (u.carry k)) (Draw2754P.readHeader P (u.m k) j)
          (2^40+u.row.cap) (fun _ => 0) default) → u.trial.tape.ev (sumAt y') ≤ R)
    (low : 3 ≤ Q) (e : Evidence keys fail pay Q actual P d G I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  apply Final2754.mixed_horizon keys fail pay Q low e.law _ _ e.unit actual e.bridge
  · intro k hk
    by_cases large : 380688 ≤ Q-2
    · obtain ⟨p,hp,⟨w⟩⟩ := e.window k hk large
      exact hp.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr
        (Draw2754P.Window.boundOff P D Fo L cap heavy lin R hv R0 w large total hd (hdPos w large) (hdb w large)
          (hf0 w large) (hF' w large) (mean w large) (regular w large) (billL w large) (high w large) (hF w large))))
    · obtain ⟨s⟩ := e.short k hk (by omega)
      exact s.cost.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr
        (Final2754P.short_price P F s.dist s.desc (Q-2) (by omega) (by omega) s.clean)))
  · intro k hk hu
    obtain ⟨w⟩ := e.weak k hk hu
    exact WeakCase.bound P hS hK F w (by omega)

#print axioms assembleOff
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P

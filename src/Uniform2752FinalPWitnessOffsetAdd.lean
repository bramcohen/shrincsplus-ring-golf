import Uniform2752FinalPWitness
import Uniform2752FinalPWindowBoundOffsetAdd
/-!
Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752FinalPWitnessOffset.lean` (`witnessedOff`, itself adapted from `witnessed` of `Uniform2752FinalPWitness.lean`, the
scan-point twin of `Uniform2754FinalWitness.lean:49-69`). Namespace `Strong2754P`. `shortBill`, `Witness`, `witnessed` are imported, not restated.
`witnessedOffAdd` is `witnessedOff` with the window branch calling `Draw2754P.Window.boundOffAdd` (Uniform2752FinalPWindowBoundOffsetAdd.lean)
instead of `Window.boundOff`. The module `Uniform2752FinalPJoinOffset` is not imported.

Changes against `witnessedOff`: the per-window hypotheses `hf0`, `hF'`, `billL` are removed and replaced by the single additive per-window
hypothesis (same quantification as `boundOffAdd`, every window `u` with `380688 <= Q-2`, `F := Fo`)
`hA : diagonal u.trial.tape.toLaw (lit (cutoff P) (liftScore u.x P))/(4*((cutoff P)/2^127)) <= u.rate*(Fo u.row*L)/(10^6*2^127)`.
The ledger is still renamed `Lg` (`L` is the bill bound of `hv`). All other hypotheses (`hv`, `R0`, `total`, `hd`, `hdPos`, `hdb`, `mean`,
`regular`, `high`, `hF`, `low`, `e`) and the conclusion `actual <= ENNReal.ofReal (Q*(1/2^127))` are those of `witnessedOff`; the proof is
unchanged except for the window call.

Why `hf0`/`hF'`/`billL` are gone (A26): the multiplicative share `(1-f)*ev(bill)/2^127 <= ev(rest)` is false when the law puts all mass
on loads <= 2b (rest = 0, bill > 0); the additive diagonal bound needs no lower bound on `rest`.

Constants that became functions of `P`, and literals that stay: as in `witnessedOff` and `Window.boundOffAdd`.

Named hypotheses and 5713 status (none new; none beyond items 1 and 15 is an acceptance-interval item):
(a) none new;
(b) `hE : MeanCapEnds H` (`meanCapEnds_5713`), `hS : EndSmaller H` (`end_smaller_5713`), `hK : InScanH H P` (acceptance interval,
    CandidateObligations items 1 and 15, `InScan5713`), `D`, `Fo`, `L`, `hdPos` (data supplied by the consumer);
(c) open numeric items: `hv` (numeric nine-row check on `availableOff`), `hdb`, `hF`, `hA`, `Lg` (ledger), `F : ShortWeak P d B`, `total`, `hd`,
    `mean`, `regular`, `high`. `hA` is not discharged by `Mixture.covers` (Alias29Conditional.lean:57): `Block` gives only the value of the
    fee and of the id, nothing for `cut(b,.)^2/2^254`; a block-level bound on `cut(b,.)^2/(4b)` by the matching share of `F*L/(10^6*2^127)`
    would discharge it.
No `_5713` corollary is stated: the (c) items are not discharged by existing `_5713` lemmas.

Joint satisfiability: `D w = cutoff P` and `hA` taken as the diagonal bound itself give `0 < D u.row <= cutoff P`; `hv` is then
`Funded.ValidAt P cap heavy lin` (true at `K = 4379`) for `Fo = 0`, `L = 10^6*(ratio P*u.g.sumFee Load.directFee)`; the rest are the
hypotheses of `witnessed`.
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

theorem witnessedOffAdd (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} (hE : MeanCapEnds H) (hS : EndSmaller H)
    (hK : InScanH H P) {aL dL : ℚ} (Lg : External.Ledger actualLaw largeLaw aL dL)
    {d B : ℚ} (F : Final2754P.ShortWeak P d B)
    (D Fo : Row → ℚ) (L cap heavy lin R : ℚ) (hv : Draw2754P.FundedOff.ValidAtOff P D Fo L cap heavy lin) (R0 : 0 ≤ R)
    {a dd : ℚ} (total : a+dd ≤ cap) (hd : dd ≤ heavy)
    {G I J : Type} [Fintype G] [Fintype I] [Fintype J]
    (hdPos : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 → 0 < D u.row)
    (hdb : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 → D u.row ≤ Draw2754P.cutoff P)
    (hA : ∀ {p : ℚ} (u : Draw2754P.Window P G I J (Q-2) p), 380688 ≤ Q-2 →
      _root_.Short2755.Primary.RootGame.diagonal u.trial.tape.toLaw
        (Moment.lit (Draw2754P.cutoff P) (Draw2754P.liftScore u.x P))/(4*((Draw2754P.cutoff P)/2^127)) ≤
      u.rate*(Fo u.row*L)/(10^6*2^127))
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
        (Draw2754P.Window.boundOffAdd P D Fo L cap heavy lin R hv R0 w large total hd (hdPos w large) (hdb w large)
          (hA w large) (mean w large) (regular w large) (high w large) (hF w large))))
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

#print axioms witnessedOffAdd
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P

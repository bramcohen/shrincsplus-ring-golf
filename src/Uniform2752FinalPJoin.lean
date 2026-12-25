import Uniform2752FinalPWindow
import Uniform2752FinalPClean
import Uniform2752FinalPWeak
import Uniform2754FinalPCases
import Uniform2754FinalOuter
import Uniform2754FinalWeak
import Tight
/-!
Statement and proofs; built by the lead before landing.

Restates, at any scan point `P : Alias29.U2754.DigestP.Point` (scan count `P.K = 29*P.h`), the declarations of
`Uniform2754FinalJoin.lean`, in namespace `Strong2754P` (the old file uses `Final2754`; `Strong2754P` is the namespace of the
other P assemblies, so `Final2754P.Interval` and `Final2754.mixed_horizon` are written out):
* `Short P d J q p` (old `Short`, `:21-26`): the short-row data. The old cost `20*Sm.avg ...` became `(d+16)*Sm.avg ...` (as in
  `short_price P F`), and `1/2/scaled` became `1/2/Final2754P.scaled P`;
* `WeakCase P q p` (old `WeakCase`, `:28-41`): `base : Final2754P.Clean P`, and `Draw2754.acceptance` became
  `Uniform2754.Calls.DigestP.acceptance P`;
* `WeakCase.bound` (old `:43-47`): `p <= ENNReal.ofReal (3*allowanceAt q)`;
* `Evidence P d keys fail pay Q actual G I J` (old `Evidence`, `:49-58`): the window field is `Draw2754P.Window P G I J (Q-2) p`
  (the type parameter `G` of `Window` is the grid index type);
* `assemble` (old `:60-74`): `actual <= ENNReal.ofReal (Q*(1/2^127))` for `3 <= Q`.
The proofs are the old ones with the renames; `mixed_horizon`, `retry_limit`, `earlyCharge`, `perAction`, `Laws`, `strong`,
`usable` are point free and used as is.

Constants that became functions of `P`: `scaled` (`Final2754P.scaled P`), `Clean` (`Final2754P.Clean P`), `acceptance`
(`DigestP.acceptance P`), `Window` (`Draw2754P.Window P G`), `short_price`, `weak_total` (`Final2754P.*`, with `F`), `early_limit`
(`Final2754P.Interval.early_limit`, with `hS`, `hK`), `Window.bound` (`Draw2754P.Window.bound P`). Literals and point free
declarations that stay as in the old file: `380688`, `2^40`, `2^41`, `2^48`, `2^272`, `2^344`, `1/2^132`, `1/2^127`, `Alt131.c`,
`Sm.avg`, `tightG`, `tightTable`, `Weak.Nmax`, `allowanceAt`, `perAction`, `biasFactor`.

Deviations from a pure rename: (1) the old `fit : Fits room` and `ok : 0 <= room + Draw2754.gain` of `assemble` are replaced by the
named hypotheses below; (2) the grid and heavy-charge data `u.g`, `u.c` are fields of each window, so `mean`, `regular`, `high`
and `hF` are hypotheses for every window `u : Draw2754P.Window P G I J (Q-2) p` with `380688 <= Q-2`, while `total`, `hd`, `a`, `d`
are global; (3) `Short` takes the parameter `d` (the old literal `20` is `d+16` with `d = 4` at the 2,754 point).

Named hypotheses, the running list (same names as `Uniform2752FinalPSchedule`, `Uniform2752FinalPClean`, `Uniform2752FinalPWeak`):
* `WeakCase.bound`: `F : Final2754P.ShortWeak P d B` (short and weak price data, consumed by `weak_total`; 5713 instance: needs
  numeric facts about `ShortWeak`, not an existing `_5713` lemma, kind (c)), `hS : EndSmaller H` (kind (b): `end_smaller_5713`),
  `hK : InScanH H P` (acceptance interval, CandidateObligations items 1 and 15, `H` a parameter; kind (b): `InScan5713`);
* `assemble`: `hS`, `hK`, `F` as above (used through `WeakCase.bound`, so `d`, `B` are those of `F`); `cap heavy lin R`, `hv : Draw2754P.Funded.ValidAt P cap heavy lin`
  (kind (c): nine-row numeric check at `K = 5713`), `R0 : 0 <= R`, `a d`, `total : a+d <= cap`, `hd : d <= heavy`, and for every
  window `mean`, `regular`, `high`, `hF` (the ledger inequalities and header forecast of `Draw2754P.Window.bound`; kind (c): the numeric bill of the
  candidate's ledger, separate open item).
  `hE : MeanCapEnds H` and `L : External.Ledger ..` are not needed here: the `Clean P` and `Short` data are fields of `Evidence`
  (they are produced by `Uniform2752FinalPClean.clean` / `short_mean`, which take `hE`, `hK`, `L`).
None of the hypotheses is a P-scaled budget. Whether the candidate's ledger meets the ledger inequalities, whether `ValidAt` holds
at `K = 5713`, whether `hF` holds and whether `ShortWeak P d B` holds are separate open numeric items. The 2,754 instances are the old
`Ledger2754.unscaled`, `reprice` (`total`, `hd`, `mean`, `regular`, `high`), `Funded.valid` (`hv`) at `cap = 22451`, `heavy = 3200`,
`lin = 40000`, and the old `Final2754.ShortWeak` facts. No `_5713` corollary is stated: `F`, `hv`, `total`, `hd`, `mean`, `regular`,
`high`, `hF` are not discharged by an existing `_5713` lemma (`hS` alone reduces to `end_smaller_5713`).

Joint satisfiability: `EndSmaller 5713` is proved and `InScanH 5713 P` holds for `4379 <= P.K <= 5713`; at `K = 4379` the remaining
hypotheses are the outputs of `reprice`, `Funded.valid`, the old header forecast and the old `ShortWeak` data.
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

structure Short (P : _root_.Alias29.U2754.DigestP.Point) (d : ℚ) (J : Type) [Fintype J] (q : ℕ) (p : ℝ≥0∞) where
  dist : Law J
  desc : J → Key
  clean : Sm.avg dist desc (2^40+tightG.cap) ≤ 1/2/Final2754P.scaled P
  cost : p ≤ ENNReal.ofReal (((q*Alt131.c + (d+16)*Sm.avg dist desc (q+8)+1/2^344):ℚ):ℝ)

structure WeakCase (P : _root_.Alias29.U2754.DigestP.Point) (q : ℕ) (p : ℝ≥0∞) where
  a : Wide.SetData
  base : Final2754P.Clean P
  w : Row
  hw : q > 2^48 → w ∈ tightTable ∧ w.lo ≤ q
  size : 2^40+w.cap ≤ Weak.Nmax
  x : ℚ
  once : 1-x ≤ 1/2^272
  n : ℕ
  calls : n ≤ 2^41
  cost : p ≤ ENNReal.ofReal (((q*(Alt131.c + _root_.Uniform2754.Calls.DigestP.acceptance P *
      Wide.mean a (2^40+w.cap)) + Final2754.earlyCharge a q w + (1-x^n)):ℚ):ℝ)

theorem WeakCase.bound (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} (hS : EndSmaller H) (hK : InScanH H P)
    {d B : ℚ} (F : Final2754P.ShortWeak P d B) {q : ℕ} {p : ℝ≥0∞} (w : WeakCase P q p) (low : 1 ≤ q) :
    p ≤ ENNReal.ofReal ((3*allowanceAt q:ℚ):ℝ) :=
  w.cost.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr
    (Final2754P.weak_total P F w.a w.base w.size
      (Final2754P.Interval.early_limit hS P hK w.a w.base q low w.w w.hw)
      (Final2754.retry_limit low w.once w.calls))))

variable {K : Type} (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)

structure Evidence (P : _root_.Alias29.U2754.DigestP.Point) (d : ℚ) (G I J : Type)
    [Fintype G] [Fintype I] [Fintype J] : Prop where
  law : Laws keys fail
  short : ∀ k, strong (fail k) → Q-2 < 380688 → Nonempty (Short P d J (Q-2) (pay k))
  window : ∀ k, strong (fail k) → 380688 ≤ Q-2 →
    ∃ p : ℚ, pay k ≤ ENNReal.ofReal (p:ℝ) ∧ Nonempty (Draw2754P.Window P G I J (Q-2) p)
  weak : ∀ k, ¬strong (fail k) → usable (fail k) → Nonempty (WeakCase P (Q-2) (pay k))
  unit : ∀ k, ¬usable (fail k) → pay k ≤ 1
  bridge : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      (expectedValue keys pay + ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))

theorem assemble (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} (hS : EndSmaller H) (hK : InScanH H P)
    {d B : ℚ} (F : Final2754P.ShortWeak P d B)
    (cap heavy lin R : ℚ) (hv : Draw2754P.Funded.ValidAt P cap heavy lin) (R0 : 0 ≤ R)
    {a dd : ℚ} (total : a+dd ≤ cap) (hd : dd ≤ heavy)
    {G I J : Type} [Fintype G] [Fintype I] [Fintype J]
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
    (low : 3 ≤ Q) (e : Evidence keys fail pay Q actual P d G I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  apply Final2754.mixed_horizon keys fail pay Q low e.law _ _ e.unit actual e.bridge
  · intro k hk
    by_cases large : 380688 ≤ Q-2
    · obtain ⟨p,hp,⟨w⟩⟩ := e.window k hk large
      exact hp.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr
        (Draw2754P.Window.bound P cap heavy lin R hv R0 w large total hd (mean w large) (regular w large)
          (high w large) (hF w large))))
    · obtain ⟨s⟩ := e.short k hk (by omega)
      exact s.cost.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr
        (Final2754P.short_price P F s.dist s.desc (Q-2) (by omega) (by omega) s.clean)))
  · intro k hk hu
    obtain ⟨w⟩ := e.weak k hk hu
    exact WeakCase.bound P hS hK F w (by omega)

#print axioms WeakCase.bound
#print axioms assemble
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P

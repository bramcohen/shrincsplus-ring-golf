import Uniform2752FinalPJoin
import Uniform2752FinalPPrice
import Uniform2752FinalPClean
import Uniform2752FinalPScan
/-!
Statement and proofs; built by the lead before landing.

Restates, at any scan point `P : Alias29.U2754.DigestP.Point` (scan count `P.K = 29*P.h`), the declarations of
`Uniform2754FinalWitness.lean`, in namespace `Strong2754P` (the old file uses `Final2754`):
* `shortBill d q u` (old `shortBill`, `:22-23`): `q*Alt131.c + (d+16)*average u (q+8) + 1/2^344`. It does not depend on `K`, but the old
  literal `20` is `d+16` with `d = 4` at the 2,754 point, exactly as in `Short` of `Uniform2752FinalPJoin` and `short_price P F`, so it
  takes the parameter `d` and `Final2754.shortBill` (which has `20`) is not reused;
* `Wide.Scan2754P.weakBill P h q w t n` (old `weakBill`, `:25-28`): already on main in `Uniform2752FinalPPrice`; used as is;
* `Witness P d G I J` (old `Witness`, `:30-47`): the fields `law`, `short`, `window`, `weak`, `unit`, `bridge`. `window` carries
  `Nonempty (Draw2754P.Window P G I J (Q-2) p)` (`G` the grid index type of `Window`), `weak` takes `t : DigestP.Carry P`
  and `weakBill P`;
* `witnessed` (old `:49-69`): `actual <= ENNReal.ofReal (Q*(1/2^127))` for `3 <= Q`, with the proof of the old file and the renames
  `Fits room`/`ok` -> the named hypotheses below, `short_price` -> `Final2754P.short_price P F`, `short_mean fit ok` ->
  `short_mean hE P hK L`, `clean fit ok` -> `clean hE P hK L`, `Wide.Scan2754.once h t` -> `Wide.Scan2754P.once P h t hK`,
  `WeakCase.bound` of `Uniform2752FinalPJoin`.

Constants that became functions of `P`: the acceptance (inside `weakBill P`), `tries P h t`, `scaled P` (inside `Clean P`, `short_mean`),
`Window P`, `Carry P`. Literals and point free declarations that stay: `380688`, `2^40`, `2^41`, `2^48`, `2^344`, `1/2^132`, `1/2^127`,
`Alt131.c`, `average`, `tightTable`, `Weak.Nmax`, `perAction`, `biasFactor`, `earlyCharge`, `Wide.data`, `Wide.mean`.

Deviations from a pure rename: (1) `shortBill` takes `d` (see above); (2) the old `fit` and `ok` of `witnessed` are the hypotheses below, and
the grid and heavy-charge data are fields of each window, so `mean`, `regular`, `high`, `hF` are hypotheses for every window with
`380688 <= Q-2` while `total`, `hd`, `aL`, `dd` are global (as in `Join.assemble`); (3) the `Clean P` datum, which the old file
took from `clean fit ok`, is built inside `witnessed` from `hE`, `hK`, `L`.

Named hypotheses, the running list (same names as `Uniform2752FinalPJoin`, `Uniform2752FinalPClean`, `Uniform2752FinalPSchedule`):
* `hE : MeanCapEnds H` (kind (b): `meanCapEnds_5713`), `hK : InScanH H P` (acceptance interval, CandidateObligations items 1 and 15,
  `H` a parameter; kind (b): `InScan5713`), `hS : EndSmaller H` (kind (b): `end_smaller_5713`);
* `L : External.Ledger actualLaw largeLaw aL dL` (consumed by `clean`, `short_mean`; kind (c): the numeric bill of the candidate's ledger);
* `F : Final2754P.ShortWeak P d B` (kind (c): numeric facts about `ShortWeak`, no `_5713` lemma);
* `cap heavy lin R`, `hv : Draw2754P.Funded.ValidAt P cap heavy lin` (kind (c): nine-row numeric check at `K = 5713`), `R0 : 0 <= R`,
  `total : a+dd <= cap`, `hd : dd <= heavy`, and for every window `mean`, `regular`, `high`, `hF` (ledger inequalities and header
  forecast of `Draw2754P.Window.bound`; kind (c)).
None of them is a P-scaled budget. Whether the candidate's ledger meets the ledger inequalities, whether `ValidAt` holds at `K = 5713`,
whether `hF` holds and whether `ShortWeak P d B` holds are separate open numeric items. The 2,754 instances are the old
`Ledger2754.unscaled` (`L`), `reprice` (`total`, `hd`, `mean`, `regular`, `high`), `Funded.valid` (`hv`) at `cap = 22451`,
`heavy = 3200`, `lin = 40000`, and the old `Final2754.ShortWeak` facts at `d = 4`. No `_5713` corollary is stated: `L`, `F`, `hv`,
`mean`, `regular`, `high`, `hF` are not discharged by an existing `_5713` lemma (`hE`, `hK`, `hS` alone reduce to `meanCapEnds_5713`,
`InScan5713`, `end_smaller_5713`).

Joint satisfiability: `MeanCapEnds 5713` and `EndSmaller 5713` are proved and `InScanH 5713 P` holds for `4379 <= P.K <= 5713`; at
`K = 4379` the remaining hypotheses are the outputs of `Ledger2754.unscaled`, `reprice`, `Funded.valid`, the old header forecast and the
old `ShortWeak` data.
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

def shortBill (d : ℚ) (q : ℕ) (u : Key) : ℚ :=
  q*Alt131.c + (d+16)*average u (q+8)+1/2^344

variable {K : Type} (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)

structure Witness (P : _root_.Alias29.U2754.DigestP.Point) (d : ℚ) (G I J : Type)
    [Fintype G] [Fintype I] [Fintype J] : Prop where
  law : Laws keys fail
  short : ∀ k, strong (fail k) → Q-2 < 380688 →
    ∃ u, pay k ≤ ENNReal.ofReal (shortBill d (Q-2) u:ℝ)
  window : ∀ k, strong (fail k) → 380688 ≤ Q-2 →
    ∃ p : ℚ, pay k ≤ ENNReal.ofReal (p:ℝ) ∧ Nonempty (Draw2754P.Window P G I J (Q-2) p)
  weak : ∀ k, ¬strong (fail k) → ∀ h : usable (fail k),
    ∃ w t n, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
      2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41 ∧
      pay k ≤ ENNReal.ofReal (Wide.Scan2754P.weakBill P h (Q-2) w t n:ℝ)
  unit : ∀ k, ¬usable (fail k) → pay k ≤ 1
  bridge : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      (expectedValue keys pay + ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))

theorem witnessed (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} (hE : MeanCapEnds H) (hS : EndSmaller H)
    (hK : InScanH H P) {aL dL : ℚ} (L : External.Ledger actualLaw largeLaw aL dL)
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
    (low : 3 ≤ Q) (e : Witness keys fail pay Q actual P d G I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  apply Final2754.mixed_horizon keys fail pay Q low e.law _ _ e.unit actual e.bridge
  · intro k hk
    by_cases large : 380688 ≤ Q-2
    · obtain ⟨p,hp,⟨w⟩⟩ := e.window k hk large
      exact hp.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr
        (Draw2754P.Window.bound P cap heavy lin R hv R0 w large total hd (mean w large) (regular w large)
          (high w large) (hF w large))))
    · obtain ⟨u,hu⟩ := e.short k hk (by omega)
      have m := Final2754P.short_price P F oneKey (fun _ => u) (Q-2) (by omega) (by omega)
        (short_mean hE P hK L oneKey (fun _ => u))
      unfold Sm.avg at m
      rw [RootGame.const] at m
      exact hu.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr m))
  · intro k hk h
    obtain ⟨w,t,n,hw,size,hn,paid⟩ := e.weak k hk h
    have b : WeakCase P (Q-2) (pay k) :=
      ⟨Wide.data h, clean hE P hK L, w, hw, size, _, Wide.Scan2754P.once P h t hK, n, hn, paid⟩
    exact WeakCase.bound P hS hK F b (by omega)

#print axioms witnessed
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P

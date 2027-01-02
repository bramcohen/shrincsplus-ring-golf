import Uniform2752FinalPJoin
import Uniform2752FinalPWitness
import Uniform2752FinalPInterval
import Uniform2752FinalPWitnessOffsetAdd
import Uniform2752FinalPFundedOffPoint
/-!
Statement and proofs; built by the lead before landing.

Adapted from `witnessed_scan` of `Uniform2752FinalPTop.lean` (itself the scan-point twin of `Uniform2754FinalPTop.lean`) and from
`witnessedOffAdd` of `Uniform2752FinalPWitnessOffsetAdd.lean`. Namespace `Strong2754P`, as `Uniform2752FinalPTop`. `assemble_scanOffAdd` is not
stated: `assembleOff` has no Add twin.

Statement: `witnessed_scanOffAdd` is `witnessed_scan` with the final call `witnessed` replaced by `witnessedOffAdd`, at the scan point
`P = point2752` (K = 5713, `P.h = 197`), with the funding data of the landed `validAtOff_point2752`:
`D := Dpt`, `Fo := Fpt` (`= 28/100`), `L := 19573`, `cap := 21423`, `heavy := 1850`, `lin := 40000`, `hv := validAtOff_point2752`.

Choice of `P`: the funding data are numeric, proved for `point2752` only (`validAtOff_point2752`), so the theorem is stated at `P = point2752`,
not for every `P` with `InScanH H P`. The parameter `H` and `hK : InScanH H point2752` stay (they feed `shortWeak_interval E P hK` and
`witnessedOffAdd`); `H := 5713` is the intended instance.

Changes against `witnessed_scan`: (1) `P` fixed to `point2752`; (2) `hv`, `cap`, `heavy`, `lin`, `R` replaced by the literals above and `hv` by
`validAtOff_point2752` (`R` stays a parameter, with `R0`); (3) `hdPos`, `hdb` are proved, not assumed: `dptEntry` gives `0 < Dpt w` and
`Dpt w <= cutoff5713` for every row of `AllRows.rows` (nine-case split, as in `validAtOff_point2752`), applied to `u.entry`, and
`cutoff point2752 = cutoff5713` by `cutoff_point2752`; (4) the per-window ledger hypotheses of `witnessed_scan` are those of `witnessedOffAdd`,
with `hA` added (the additive diagonal bound, same quantification as `Window.boundOffAdd`, `F := Fpt`, `L := 19573`); (5) `F : ShortWeak P d B` is
`shortWeak_interval E P hK` (`d = 6`, `B = 28688/10000`), as in `witnessed_scan`. The conclusion is `actual <= ENNReal.ofReal (Q*(1/2^127))`.

Why `hA` replaces `hf0`/`hF'`/`billL` (A26): the multiplicative share `(1-f)*ev(bill)/2^127 <= ev(rest)` is false when the law puts all mass on
loads <= 2b; the additive diagonal bound needs no lower bound on `rest`.

Literals that stay: `6`, `28688/10000`, `380688`, `2^127`, and the funding data `19573`, `21423`, `1850`, `40000`, `28/100` and the offsets of `Dpt`.

Named hypotheses and 5713 status:
(a) none new;
(b) `hK : InScanH H point2752` (acceptance interval, CandidateObligations items 1 and 15; `InScan5713`), `E : Ends H` (`ends_5713`),
    `hS : EndSmaller H` (`end_smaller_5713`), `hE : MeanCapEnds H` (`meanCapEnds_5713`);
(c) open: `Lg : External.Ledger actualLaw largeLaw aL dL` (ledger), `R0`, `total`, `hd`, `mean`, `regular`, `high`, `hF`, `hA`.
    The funding row check `hv` is no longer hypothetical: it is `validAtOff_point2752`. `hA` is not discharged by `Mixture.covers`
    (Alias29Conditional.lean:57); a block-level bound on `cut(b,.)^2/(4b)` by the matching share of `F*L/(10^6*2^127)` would discharge it.
No `_5713` corollary is stated: the (c) items are not discharged by existing `_5713` lemmas.

Joint satisfiability: `hv` is a closed literal; with `Fpt = 28/100` and `L = 19573`, `hA` is the diagonal bound itself and is satisfied by any
window whose block data meet it; the rest are the hypotheses of `witnessed_scan` with `InScanH 5713 point2752` proved.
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
open Draw2754P.FundedOffPoint

variable {K : Type} (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)

theorem dptEntry {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows) :
    0 < Dpt w ∧ Dpt w ≤ Draw2754P.FundedOffPointA.cutoff5713 := by
  simp only [AllRows.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact ⟨Dpt_pos_G, Dpt_le_G⟩
  · exact ⟨Dpt_pos_H, Dpt_le_H⟩
  · exact ⟨Dpt_pos_I, Dpt_le_I⟩
  · exact ⟨Dpt_pos_J, Dpt_le_J⟩
  · exact ⟨Dpt_pos_K, Dpt_le_K⟩
  · exact ⟨Dpt_pos_L, Dpt_le_L⟩
  · exact ⟨Dpt_pos_M, Dpt_le_M⟩
  · exact ⟨Dpt_pos_N, Dpt_le_N⟩
  · exact ⟨Dpt_pos_O, Dpt_le_O⟩

theorem witnessed_scanOffAdd {H : ℕ} (E : Ends H) (hE : MeanCapEnds H)
    (hS : EndSmaller H) (hK : InScanH H point2752) {aL dL : ℚ} (Lg : External.Ledger actualLaw largeLaw aL dL)
    (R : ℚ) (R0 : 0 ≤ R)
    {a dd : ℚ} (total : a+dd ≤ 21423) (hd : dd ≤ 1850)
    {G I J : Type} [Fintype G] [Fintype I] [Fintype J]
    (hA : ∀ {p : ℚ} (u : Draw2754P.Window point2752 G I J (Q-2) p), 380688 ≤ Q-2 →
      _root_.Short2755.Primary.RootGame.diagonal u.trial.tape.toLaw
        (Moment.lit (Draw2754P.cutoff point2752) (Draw2754P.liftScore u.x point2752))/(4*((Draw2754P.cutoff point2752)/2^127)) ≤
      u.rate*(Fpt u.row*19573)/(10^6*2^127))
    (mean : ∀ {p : ℚ} (u : Draw2754P.Window point2752 G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio point2752*u.g.sumFee Load.linearFee ≤ 40000/10^6)
    (regular : ∀ {p : ℚ} (u : Draw2754P.Window point2752 G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio point2752*u.g.sumFee Load.directFee + R ≤ a/10^6)
    (high : ∀ {p : ℚ} (u : Draw2754P.Window point2752 G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio point2752*(u.c.pooledCost + 2/10^16) ≤ dd/10^6)
    (hF : ∀ {p : ℚ} (u : Draw2754P.Window point2752 G I J (Q-2) p), 380688 ≤ Q-2 →
      ∀ y' : Place → I → ℚ, (∀ j, u.trial.tape.ev (y' j) ≤ u.ν.ev fun k =>
        batch (Draw2754P.conditionalDraw point2752 (u.m k) (u.carry k)) (Draw2754P.readHeader point2752 (u.m k) j)
          (2^40+u.row.cap) (fun _ => 0) default) → u.trial.tape.ev (sumAt y') ≤ R)
    (low : 3 ≤ Q) (e : Witness keys fail pay Q actual point2752 6 G I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  witnessedOffAdd keys fail pay Q actual point2752 hE hS hK Lg (shortWeak_interval E point2752 hK) Dpt Fpt
    19573 21423 1850 40000 R validAtOff_point2752 R0 total hd
    (fun u _ => (dptEntry u.entry).1)
    (fun u _ => by
      rw [Draw2754P.FundedOffPointA.cutoff_point2752]
      exact (dptEntry u.entry).2)
    hA mean regular high hF low e

#print axioms dptEntry
#print axioms witnessed_scanOffAdd
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P

import Uniform2752FinalPFunded
import Uniform2752FinalPWindowSched
import Uniform2754HeaderPScale
import Uniform2754HeaderPForecast
import Uniform2754DrawPReplay
import Alias29Physical
import Alias29ExternalFees

/-! Statement and proofs; built by the lead before landing.

Scan-point twins, in namespace `Draw2754P`, for a scan point `P : DigestP.Point` (`P.K = 29*P.h`), of

* `fromDraws` (Uniform2754HeaderReplay.lean:29-97), together with the part of its range it needs:
  `highReplay`/`highReplay_iff` (:17-27) are not restated; `highReplay` is the unfolded form
  `∀ j, μ.ev (y j) ≤ ν.ev fun k => batch (conditionalDraw P (m k) (carry k)) (big.readAt m k j) (2^40+w.cap) (fun _ => 0) default`
  (as in Uniform2754FinalPReplay `high_replay`), and the single step of `highReplay_iff` that is used is reproved inside
  `fromDraws` from `same_draw P` (the proof of `high_replay_raw`);
* `joined` (Uniform2754HeaderJoin.lean:17-53).

Constants that became functions of `P`: `ratio` -> `ratio P`, `replay` -> `replay P`, `liftScore x` -> `liftScore x P`,
`cutoff` -> `cutoff P`, `readHeader` -> `readHeader P`, `conditionalDraw` -> `conditionalDraw P`, `carry : K → Carry P`,
`sum_scale`, `bill_scale`, `joint_scale` -> the P versions (Uniform2754HeaderPScale). `window` is the module
Uniform2752FinalPWindowSched `window P cap heavy lin` (its side condition is `1 ≤ r`, taken from `windowRows`, so no `InScanH`),
and `funded2754` is `CellChoice.PrefixP.funded2754 P cap heavy lin hv` of Uniform2752FinalPFunded.
Literals that are not functions of `K` and stay as in the old file: `380688`, `2^40`, `2^127`, `10^6`, `2/10^16`, `512`, `Alt131.c`,
the nine rows, the `1`-bound `r ≥ 1`. The old literals `22451` (`a + d ≤ cap`), `3200` (`d ≤ heavy`), `40000` (`lin`) are the parameters
`cap`, `heavy`, `lin`.

Named hypotheses (none is an acceptance-interval item 1 or 15):
* `hv : Funded.ValidAt P cap heavy lin`: the nine-row numeric check on `available` (proved at the 2,754 reference point by
  `Funded.valid`; stated at K = 5713 in Uniform2752FinalPFundedPoint, open there).
* `total : a + d ≤ cap`, `hd : d ≤ heavy`, `mean`, `regular`, `high` (and in `joined` the reserve `R` below): the numeric bill of the
  candidate tables, a separate open item. Nothing here claims the 22400 budget at any K. The 2,754 instance is `reprice`
  (Uniform2754HeaderLedger.lean:16).
* In `joined`, `hF` is the instance of `header_forecast` (Uniform2754HeaderForecast.lean:44) at `readHeader P`, with the reserve `R`
  as a parameter in place of the literal `headerReserve = 157263/10^12`, together with `0 ≤ R`. The P twin of `header_forecast`
  (needs the P twin of `extra_total` of Uniform2754HeaderAllowance.lean:37) is not yet on main, so it enters as `hF`.
  `conservative` (`headerReserve ≤ ratio/10^6`) is not used by `joined` and is not restated.

Joint satisfiability: at K = 4379 with `cap = 22451`, `heavy = 3200`, `lin = 40000`, `R = 157263/10^12` these are the hypotheses of the old
`fromDraws`/`joined`, which are instantiated by `reprice`. -/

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

theorem fromDraws (P : _root_.Alias29.U2754.DigestP.Point) (cap heavy lin : ℚ)
    (hv : Funded.ValidAt P cap heavy lin)
    {q : ℕ} (t : Trial I q) {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG)
    (x : Place → I → ℚ) {a d : ℚ} (total : a+d ≤ cap) (hd : d ≤ heavy)
    (nn : ∀ j i, 0 ≤ x j i) (ν : Law K) (m : K → Mask (Fin 512))
    (g : Load.Grid B) (localLaw : Load.TableLaw g)
    (carry : K → _root_.Alias29.U2754.DigestP.Carry P)
    (ordinary : replay P localLaw w ν m t.tape.toLaw x carry)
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
    CellChoice.Prefix.loaded q p ≤ q*(1/2^127) := by
  let old : K → _root_.Alias29.Digest.Carry := fun _ _ _ _ _ _ => 0
  have hw : w ∈ tightTable := by
    change w ∈ AllRows.rows.map Prod.fst
    exact List.mem_map.mpr ⟨(w,r), h, rfl⟩
  have h1 := (windowRows w r h).1
  have hr := zero_le_one.trans h1
  have l := (replay_iff P localLaw w ν m _ _ carry old).mp ordinary
  have u : big.Replay w ν m old t.tape.toLaw y := by
    have e : ∀ k, conditionalDraw P (m k) (carry k) = Load.conditionalDraw (m k) (old k) :=
      fun k => same_draw P (m k) (carry k) (old k)
    intro j
    have hj := large j
    simp only [e] at hj
    exact hj
  have marg := localLaw.marginal w ν m t.tape.toLaw x l
  let mix := g.mixture w ν m t.tape.toLaw x hw marg
  have first : t.tape.ev (sumAt (liftScore x P)) ≤ r*lin/10^6 := by
    rw [sum_scale,mul_div_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (mix.ordinaryMean.trans
      (g.rescale w r h Load.linearFee Load.linearNN)) (ratio_pos P).le) ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left mean hr
  have reg : t.tape.ev (bill (cutoff P) (liftScore x P)) + z ≤ r*a/10^6 := by
    rw [bill_scale,mul_div_assoc]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (mix.ordinary.trans
      (g.rescale w r h Load.directFee Load.directNN)) (ratio_pos P).le) hz) ?_
    rw [mul_left_comm (ratio P),←mul_add]
    exact mul_le_mul_of_nonneg_left regular hr
  have heavyB : t.tape.ev other ≤ r*r*d/10^6/2^127 + Cap.F w := by
    refine excess.trans (add_le_add_left (div_le_div_of_nonneg_right ?_ (by positivity)) _)
    rw [sum_scale,mul_div_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ((big.aggregate w ν m old _ _ u).trans
      (c.total w r h hw ν m)) (ratio_pos P).le) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left high (mul_nonneg hr hr))
    rw [mul_left_comm (r*r),mul_add (r*r)]
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (le_mul_of_one_le_left (by norm_num) (by nlinarith)) _) (ratio_pos P).le
  have joint := Reweighted.tape t.tape.toLaw ν (lit width x) w hw Census.tier
    (fun k => (m k).allowed) (fun k => (m k).weight) (g.test Load.LocalLaw.clipper) (fun k => (m k).limits)
    (fun k u => census u _ _ _ _ (m k).hx (m k).ha (m k).hb (m k).hc (m k).hd)
    (g.good _ Load.LocalLaw.pos) (fun k => (m k).law) (fun k => (m k).exactRate)
    (marg _ Load.LocalLaw.zero Load.LocalLaw.pos) (fun j l' ne => (localLaw.binary _ _ _ _ _ l j l' ne).le)
  exact CellChoice.PrefixP.funded2754 P cap heavy lin hv t w r h low edge
    (window P cap heavy lin t.tape.toLaw (liftScore x P) h1 total hd
      (fun j i => mul_nonneg (ratio_pos P).le (nn j i)) first (joint_scale _ _ P joint) t.tape.mx other z
      point reg heavyB) he p pay

theorem joined (P : _root_.Alias29.U2754.DigestP.Point) (cap heavy lin R : ℚ)
    (hv : Funded.ValidAt P cap heavy lin) (R0 : 0 ≤ R)
    {q : ℕ} (t : Trial I q) {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG)
    (x : Place → I → ℚ) {a d : ℚ} (total : a+d ≤ cap) (hd : d ≤ heavy)
    (nn : ∀ j i, 0 ≤ x j i) (ν : Law K) (m : K → Mask (Fin 512))
    (g : Load.Grid B) (localLaw : Load.TableLaw g)
    (carry : K → _root_.Alias29.U2754.DigestP.Carry P)
    (ordinary : replay P localLaw w ν m t.tape.toLaw x carry)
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
    CellChoice.Prefix.loaded q p ≤ q*(1/2^127) := by
  have hw : w ∈ tightTable := by
    change w ∈ AllRows.rows.map Prod.fst
    exact List.mem_map.mpr ⟨(w,r),h,rfl⟩
  let other := fun i => (sumAt (liftScore y P) i + sumAt e i - R)/2^127
  refine fromDraws P cap heavy lin hv t h low edge x total hd nn ν m g localLaw carry ordinary mean other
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

#print axioms fromDraws
#print axioms joined
end
end Short2755.Primary.RootGame.Alias29.Draw2754P

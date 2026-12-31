import Alias29ExternalFees
import Alias29Physical
import Uniform2752FinalPFunded
import Uniform2754DrawPReplay
import Uniform2754HeaderPForecast
import Uniform2752FinalPDiagDischarge
import Uniform2752FinalPWindowOffset
import Uniform2754HeaderPScale
import Uniform2752FinalPWindowSched
import Alias29Moment
import Alias29Trajectories
import MomentMean
import Alias29Conditional
import Alias29Totals
import Alias29ContactsBill

/-! Statement and proofs; built by the lead before landing.

Fix (A) of the offset chain: `fromDrawsOffsetA`. ADAPTED from `fromDrawsOffsetAdd3` (Uniform2752FinalPFromDrawsAdd3.lean, on main) and
`fromDrawsOffset` (Uniform2752FinalPJoinedOffset.lean), `fromDrawsOffsetAdd2`, `diagAt`, `ordDiag`, `sumFee_split` (Uniform2752FinalPDiagDischarge.lean),
`Load.TableLaw.binary` (Alias29Trajectories.lean:58-73) with `Load.LocalLaw.clipper/zero/pos` (Alias29Product.lean:44-49),
`cut_scale`, `fee_scale`, `lit_scale`, `bill_scale`, `joint_scale` (Uniform2754HeaderPScale.lean:14-57), `Moment.optimalAt`
(MomentPrice.lean:15), `Block.mean`/`Block.best` and `Mixture.ordinary` (Alias29Conditional.lean:31-68), `Prefix.averaged` (Alias29Local.lean:53),
`Load.Grid.rescale` (Alias29Totals.lean:26), `Alias29.measured` (Alias29Moment.lean:13), `poolCost` (Uniform2752FinalPWindowSched.lean:60).
Scan point `P : DigestP.Point` (`P.K = 29*P.h`); namespace `Short2755.Primary.RootGame.Alias29.Draw2754P`, except `clipperAt`,
`TableLaw.binaryAt` which sit in `Short2755.Primary.RootGame.Alias29.Load` (same namespace and `open` list as the original `binary`, so every bare name resolves as there).

Idea. Put `w0 := dOff / ratio P` (`0 < w0 <= width`, `width/w0 = cutoff P/dOff`). The window moment bound `measured` is applied at the
offset `dOff = ratio P * w0` to the lifted amounts `liftScore x P`; the bill and the joint of `lit dOff (liftScore x P)` are the `ratio P`-multiples of the
bill and joint at `w0` of the unlifted `x` (`cutAt_scale`, `feeAt_scale`, `litAt_scale`, `billAt_scale`, `jointAt_scale`). The joint at `w0` comes from
`Reweighted.tape` with the clipper `clipperAt w0 v = cut w0 v/2^127` (`clipperAt_zero`, `clipperAt_pos`, `TableLaw.binaryAt`). The bill at `w0` of ONE block:
`fee_split_opt`: `fee w0 (e+s) <= e + fee width s + (width/w0 - 1)*diagAt width s` for `e, s >= 0` (`Moment.optimalAt` at parameter `w0` with `y := cut width s <= e+s`),
so the repair `e` carries NO penalty; `value_fee_split`: `p.value (fee w0) <= ordFee (width/w0-1) p`, `ordFee c p := directFee p + c*ordDiag p`
(`Prefix.averaged` with `extra = 0`, and the `Block.mean` pattern). `billOrdinary`/`billGrid`: mixture cover (`Mixture.covers (fee w0)`) and `Load.Grid.rescale`
give `ev(bill w0 x) <= r*(g.sumFee directFee + (width/w0-1)*tableCost quoteDiag)` from `cellDiag` (`sumFee_ordFee`, `ordTable`).
`reg_arith`, `close_arith`: the scalar bookkeeping (`regular`, `diagL`, `hz`, `poolCost`, `heavyB`) giving the `availableOff` bound.

Changes against `fromDrawsOffsetAdd3`: no `hzero` (the repair `extra` of every cell may be nonzero: the actual grid), no `hA`, no `repairFee`/`sumFee_repair_zero`;
`diagL : ratio P * Reentry.tableCost quoteDiag <= (F*L)/10^6` as in Add3. The conclusion is that of Add3:
`t.tape.ev t.tape.mx <= Alt131.c + availableOff P dOff F L cap heavy lin w r/2^127`. `measuredOffsetAdd`/`windowOffsetAdd` and the diagonal `diagLit` are NOT used.
Deviation from a pure rename: `fromDrawsOffsetA` reduces to `ratio P * w0 = dOff` by `obtain .. rfl`; the old proof of `hz`/`point`/`heavyB`/`first` is copied unchanged.

A26 / Fix (A) reason: the multiplicative share `(1-f)*ev(bill)/2^127 <= ev(rest)` is false (all mass on loads <= 2b), the additive diagonal of `measuredOffsetAdd`
needs the repair-free grid (`hzero`, Add3). Applying `measured` at `dOff` to the lifted amounts and moving the offset into the BILL at `w0` removes the repair term
and `hzero`: the offset penalty `(width/w0-1)*diag` is paid only by the ordinary part `s` of each block, so the statement holds on the actual grid and there is no
ordinary-only-grid obligation.

Constants that became functions of `P`: `cutoff P`, `ratio P`, `liftScore`, `availableOff P`. Literals unchanged: `2^127`, `10^6`, `380688`, `2^40`, `2/10^16`,
`512`, `Alt131.c`, `width = 78/100`; `cap heavy lin` stay parameters.

Named hypotheses and 5713 status (none is acceptance-interval item 1 or 15): (a) proved at K = 5713 by existing lemmas: `1 <= r` (`windowRows`), the nu-law data
(`total`, `hd`, `big`, `large`, `excess`) as in `fromDrawsOffset`; (b) consumer data: `dOff`, `F`, `L`, `hdPos`, `quoteDiag`, `mean`, `regular`, `high`, `point`, `hz`;
(c) open scan-range facts that no existing lemma proves at K = 5713: `cellDiag` (per-cell `E[cut(width, X_ord)^2/(4 width)] <= quoteDiag`), `diagL` (84-cell check,
2,137 against `F*L` = 5,480 for the candidate `F` 28/100, `L` 19573), `hdb : dOff <= cutoff P`.

Joint satisfiability: `quoteDiag k i := (g.dist k i).ev (fun b => ordDiag (g.cell k i b))` (`cellDiag` is `le_rfl`), `F*L := 10^6 * ratio P * tableCost quoteDiag` (`diagL` is `le_rfl`),
`dOff = cutoff P` (`0 < dOff <= cutoff P` by `cutoff_pos`), and the other hypotheses are those of `fromDrawsOffsetAdd3`; no hypothesis on the repair `extra` of the grid
is imposed, so the statement works on the actual grid. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Load
open Windows Distinct Census Finset RateAudit _root_.Alias29 Moment
open ShrincsGolfCandidate.CodeW Batch _root_.Alias29.Digest LocalLaw
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000

/-- Step (1): the clipper at the parameter `w0` (`clipper` is the case `w0 = width`). -/
def clipperAt (w0 v : ℚ) := Moment.cut w0 v / 2^127

theorem clipperAt_zero {w0 : ℚ} (hw0 : 0 < w0) : clipperAt w0 0 = 0 := by
  unfold clipperAt Moment.cut
  rw [min_eq_left (by linarith : (0:ℚ) ≤ 2*w0),zero_div]

theorem clipperAt_pos {w0 : ℚ} (hw0 : 0 < w0) (v : ℚ) (hv : 0 ≤ v) : 0 ≤ clipperAt w0 v :=
  div_nonneg (le_min hv (by linarith)) (by positivity)

variable {B I K : Type} [Fintype B] [Fintype I] [Fintype K]

namespace TableLaw

/-- Step (1): copy of `TableLaw.binary` with `clipper` replaced by `clipperAt w0` and `lit width` by `lit w0`. -/
theorem binaryAt {d : Grid B} (a : TableLaw d) (w0 : ℚ) (hw0 : 0 < w0)
    (w : Row) (ν : Law K) (m : K → Mask (Fin 512)) (μ : Law I) (x : Place → I → ℚ)
    {t : K → Carry} (h : a.Replay w ν m μ x t) (j l : Place) (ne : j ≠ l) :
    μ.ev (fun i => Moment.lit w0 x j i * Moment.lit w0 x l i) =
      ν.ev (fun k => roll (m k).law (fun u =>
        masked tier (fun z => (m z).allowed) (d.test (clipperAt w0)) k j (u j) *
        masked tier (fun z => (m z).allowed) (d.test (clipperAt w0)) k l (u l)) (2^40+w.cap) (fun _ => 0)) := by
  refine (h (fun v => clipperAt w0 (v j)*clipperAt w0 (v l))).trans ?_
  congr 1
  funext k
  rw [conditioned]
  refine congrArg (fun f => roll (m k).law f (2^40+w.cap) (fun _ => 0)) ?_
  funext u
  exact (FitsCert.two (fun i : Place => Bucket (u i)) j l ne (fun z => clipperAt w0 (a.readAt m k u j z))
    (fun z => clipperAt w0 (a.readAt m k u l z))).trans
    (congrArg₂ (· * ·) (a.atOne m k u j (clipperAt w0) (clipperAt_zero hw0) (clipperAt_pos hw0))
      (a.atOne m k u l (clipperAt w0) (clipperAt_zero hw0) (clipperAt_pos hw0)))

#print axioms binaryAt
end TableLaw
#print axioms clipperAt_zero
#print axioms clipperAt_pos
end
end Short2755.Primary.RootGame.Alias29.Load

namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 100000

/-! Step (2): scale lemmas at `ratio P * w0` (copies of `cut_scale` .. `joint_scale`). -/

theorem cutAt_scale (P : _root_.Alias29.U2754.DigestP.Point) (w0 v : ℚ) :
    Moment.cut (ratio P * w0) (ratio P * v) = ratio P * Moment.cut w0 v := by
  unfold Moment.cut
  rw [mul_min_of_nonneg _ _ (ratio_pos P).le,mul_left_comm (2:ℚ)]

theorem feeAt_scale (P : _root_.Alias29.U2754.DigestP.Point) {w0 : ℚ} (hw0 : 0 < w0) (v : ℚ) :
    Moment.fee (ratio P * w0) (ratio P * v) = ratio P * Moment.fee w0 v := by
  unfold Moment.fee
  rw [cutAt_scale P]
  have h := (ratio_pos P).ne'
  have w : w0 ≠ 0 := hw0.ne'
  field_simp
  try ring

theorem litAt_scale {I J : Type} (x : J → I → ℚ) (P : _root_.Alias29.U2754.DigestP.Point) {w0 : ℚ} :
    Moment.lit (ratio P * w0) (liftScore x P) = liftScore (Moment.lit w0 x) P := by
  funext j i
  simp only [Moment.lit,liftScore,cutAt_scale,mul_div_assoc]

theorem billAt_scale {I J : Type} [Fintype I] [Fintype J] (μ : Law I) (x : J → I → ℚ)
    (P : _root_.Alias29.U2754.DigestP.Point) {w0 : ℚ} (hw0 : 0 < w0) :
    μ.ev (Moment.bill (ratio P * w0) (liftScore x P)) = ratio P * μ.ev (Moment.bill w0 x) := by
  unfold Moment.bill liftScore
  simp only [feeAt_scale P hw0,←mul_sum,RootGame.mul]

theorem jointAt_scale {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (μ : Law I) (x : J → I → ℚ)
    (P : _root_.Alias29.U2754.DigestP.Point) {w0 : ℚ}
    (joint : pairs μ (Moment.lit w0 x) ≤ (1+1/10^6)*(μ.ev (sumAt (Moment.lit w0 x)))^2) :
    pairs μ (Moment.lit (ratio P * w0) (liftScore x P)) ≤
      (1+1/10^6)*(μ.ev (sumAt (Moment.lit (ratio P * w0) (liftScore x P))))^2 := by
  rw [litAt_scale x P,pair_scale,sum_scale,mul_pow,mul_left_comm (1+1/10^6:ℚ)]
  exact mul_le_mul_of_nonneg_left joint (sq_nonneg _)

/-! Step (3): the offset costs only the ordinary part. -/

theorem fee_split_opt {w0 : ℚ} (hw0 : 0 < w0) {e s : ℚ} (he : 0 ≤ e) (hs : 0 ≤ s) :
    Moment.fee w0 (e+s) ≤ e + Moment.fee width s + (width/w0 - 1) * diagAt width s := by
  have hw : (0:ℚ) < width := by decide +kernel
  have hw' : width ≠ 0 := hw.ne'
  have hw0' : w0 ≠ 0 := hw0.ne'
  have hy : Moment.cut width s ≤ e + s := (min_le_left _ _).trans (le_add_of_nonneg_left he)
  have key := Moment.optimalAt hw0 hy
  have eq : e + Moment.fee width s + (width/w0 - 1) * diagAt width s =
      e + s - Moment.cut width s + (Moment.cut width s)^2/(4*w0) := by
    unfold Moment.fee diagAt
    field_simp
    try ring
  rw [eq]
  exact key

/-! Step (4): one block. -/

theorem ordDiag_nn (p : _root_.Short2755.Primary.RootGame.Alias29.Block) : 0 ≤ ordDiag p := by
  unfold ordDiag
  exact sum_nonneg fun i _ => mul_nonneg (p.μ.pos i)
    (diagAt_nonneg (by decide +kernel : (0:ℚ) < width) _)

/-- The direct fee plus `c` times the diagonal of the ordinary part. -/
def ordFee (c : ℚ) (p : _root_.Short2755.Primary.RootGame.Alias29.Block) : ℚ :=
  Load.directFee p + c * ordDiag p

theorem value_fee_split (p : _root_.Short2755.Primary.RootGame.Alias29.Block) {w0 : ℚ} (hw0 : 0 < w0)
    (hle : w0 ≤ width) : p.value (Moment.fee w0) ≤ ordFee (width/w0 - 1) p := by
  have hw : (0:ℚ) < width := by decide +kernel
  have sp : ∀ i, 0 ≤ p.pre.amount (fun _ => 0) i := fun i =>
    add_nonneg le_rfl (sum_nonneg fun j _ => mul_nonneg (p.pre.pos j) (p.pre.obs j i))
  have dec : ∀ i, p.pre.amount p.extra i = p.extra i + p.pre.amount (fun _ => 0) i := by
    intro i
    change p.extra i + ∑ j, p.pre.x j * p.pre.g j i =
      p.extra i + (0 + ∑ j, p.pre.x j * p.pre.g j i)
    rw [zero_add]
  have A : p.value (Moment.fee w0) ≤ p.μ.ev (fun i => p.extra i +
      Moment.fee width (p.pre.amount (fun _ => 0) i) +
      (width/w0 - 1) * diagAt width (p.pre.amount (fun _ => 0) i)) := by
    unfold _root_.Short2755.Primary.RootGame.Alias29.Block.value
    apply RootGame.mono
    intro i
    rw [dec i]
    exact fee_split_opt hw0 (p.extraPos i) (sp i)
  rw [RootGame.add,RootGame.add,RootGame.mul] at A
  have B1 : p.μ.ev (fun i => Moment.fee width (p.pre.amount (fun _ => 0) i)) ≤ p.direct := by
    have h := p.pre.averaged p.hq (fun _ => 0) (fun _ => le_rfl)
    rw [RootGame.const,zero_add] at h
    exact h
  have B2 : p.μ.ev (fun i => Moment.fee width (p.pre.amount (fun _ => 0) i)) ≤ p.first := by
    have h1 : ∀ i, Moment.fee width (p.pre.amount (fun _ => 0) i) ≤ ∑ j, p.pre.x j * p.pre.g j i := by
      intro i
      have h := Moment.optimalAt (b := width) hw (sp i)
      have h0 : ((0:ℚ))^2/(4*width) = 0 := by simp
      have e : p.pre.amount (fun _ => 0) i = ∑ j, p.pre.x j * p.pre.g j i := by
        change 0 + ∑ j, p.pre.x j * p.pre.g j i = _
        rw [zero_add]
      linarith only [h,h0,e]
    refine (RootGame.mono p.μ h1).trans ?_
    rw [interchange p.μ (fun j i => p.pre.x j * p.pre.g j i)]
    apply sum_le_sum
    intro j _
    rw [RootGame.mul]
    exact mul_le_mul_of_nonneg_left (p.pre.first j) (p.pre.pos j)
  have hmin := le_min B1 B2
  have hd : Load.directFee p = p.μ.ev p.extra + min p.direct p.first := rfl
  have ho : ordDiag p = p.μ.ev (fun i => diagAt width (p.pre.amount (fun _ => 0) i)) := rfl
  unfold ordFee
  rw [hd,ho]
  linarith only [A,hmin]

theorem ordFee_nn {c : ℚ} (hc : 0 ≤ c) (p : _root_.Short2755.Primary.RootGame.Alias29.Block) :
    0 ≤ ordFee c p :=
  add_nonneg (Load.directNN p) (mul_nonneg hc (ordDiag_nn p))

/-! Step (5): the grid. -/

theorem sumFee_ordFee {B : Type} [Fintype B] (g : Load.Grid B) (c : ℚ) :
    g.sumFee (ordFee c) = g.sumFee Load.directFee + c * g.sumFee ordDiag := by
  unfold Load.Grid.sumFee ordFee
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro u _
  ring

theorem ordTable {B : Type} [Fintype B] (g : Load.Grid B) (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : ∀ k i, (g.dist k i).ev (fun b => ordDiag (g.cell k i b)) ≤ quoteDiag k i) :
    g.sumFee ordDiag ≤ Reentry.tableCost quoteDiag := by
  rw [sumFee_split g ordDiag]
  exact Reentry.tableMono fun k i => cellDiag k i

theorem billOrdinary {I J B : Type} [Fintype I] [Fintype J] [Fintype B] {μ : Law I} {x : J → I → ℚ}
    (d : Mixture μ x B) {w0 : ℚ} (hw0 : 0 < w0) (hle : w0 ≤ width) :
    μ.ev (Moment.bill w0 x) ≤ ∑ i, d.rate i * ordFee (width/w0 - 1) (d.b i) := by
  unfold Moment.bill
  rw [interchange μ (fun j i => Moment.fee w0 (x j i))]
  have h2 : (0:ℚ) ≤ 2*w0 := by linarith
  refine (d.covers (Moment.fee w0) ?_ (fun _ _ => Moment.nonneg hw0 _)).trans ?_
  · simp [Moment.fee,Moment.cut,min_eq_left h2]
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (value_fee_split (d.b i) hw0 hle) (d.pos i)

theorem billGrid {X K B I : Type} [Fintype X] [DecidableEq X] [Fintype K] [Fintype B] [Fintype I]
    (g : Load.Grid B) (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows)
    (ν : Law K) (m : K → Mask X) (μ : Law I) (x : _root_.Alias29.S0 X → I → ℚ)
    (hw : w ∈ tightTable) (marg : g.Marginal w ν m μ x) {w0 : ℚ} (hw0 : 0 < w0) (hle : w0 ≤ width)
    (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : ∀ k i, (g.dist k i).ev (fun b => ordDiag (g.cell k i b)) ≤ quoteDiag k i) :
    μ.ev (Moment.bill w0 x) ≤
      r * (g.sumFee Load.directFee + (width/w0 - 1) * Reentry.tableCost quoteDiag) := by
  have hκ : 0 ≤ width/w0 - 1 := sub_nonneg.mpr ((one_le_div hw0).mpr hle)
  have hr := zero_le_one.trans (windowRows w r h).1
  have s3 := g.rescale w r h (ordFee (width/w0 - 1)) (fun p => ordFee_nn hκ p)
  have e : g.sumFee (ordFee (width/w0 - 1)) ≤
      g.sumFee Load.directFee + (width/w0 - 1) * Reentry.tableCost quoteDiag := by
    rw [sumFee_ordFee]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ordTable g quoteDiag cellDiag) hκ)
  exact ((billOrdinary (g.mixture w ν m μ x hw marg) hw0 hle).trans s3).trans
    (mul_le_mul_of_nonneg_left e hr)

/-! Scalar bookkeeping. -/

theorem reg_arith {ρ r κ S T Bw z reserve a F L : ℚ} (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (hκ : 0 ≤ κ)
    (hB : Bw ≤ r*(S + κ*T)) (diagL : ρ*T ≤ (F*L)/10^6)
    (regular : ρ*S + reserve ≤ a/10^6) (hz : z ≤ r*reserve) :
    ρ*Bw + z ≤ r*a/10^6 + κ*(r*(F*L))/10^6 := by
  calc ρ*Bw + z ≤ ρ*(r*(S + κ*T)) + r*reserve :=
        add_le_add (mul_le_mul_of_nonneg_left hB hρ) hz
    _ = r*(ρ*S + reserve) + r*κ*(ρ*T) := by ring
    _ ≤ r*(a/10^6) + r*κ*((F*L)/10^6) :=
        add_le_add (mul_le_mul_of_nonneg_left regular hr)
          (mul_le_mul_of_nonneg_left diagL (mul_nonneg hr hκ))
    _ = r*a/10^6 + κ*(r*(F*L))/10^6 := by ring

theorem close_arith {M c Bp z S O r a d F L κ Pool CF : ℚ}
    (est : M ≤ c + (Bp + z + S)/2^127 + O)
    (reg : Bp + z ≤ r*a/10^6 + κ*(r*(F*L))/10^6)
    (heavyB : O ≤ r*r*d/10^6/2^127 + CF)
    (limit : (r*a + r*r*d)/10^6 ≤ Pool) :
    M ≤ c + (Pool + S + CF*2^127 + F*κ*(r*L)/10^6)/2^127 := by
  have h1 : (Bp + z + S)/2^127 ≤ (r*a/10^6 + κ*(r*(F*L))/10^6 + S)/2^127 :=
    div_le_div_of_nonneg_right (by linarith only [reg]) (by positivity)
  have h2 : (r*a/10^6 + κ*(r*(F*L))/10^6 + S)/2^127 + (r*r*d/10^6/2^127 + CF) ≤
      (Pool + S + CF*2^127 + F*κ*(r*L)/10^6)/2^127 := by
    have e : (r*a/10^6 + κ*(r*(F*L))/10^6 + S)/2^127 + (r*r*d/10^6/2^127 + CF) =
        ((r*a + r*r*d)/10^6 + κ*(r*(F*L))/10^6 + S + CF*2^127)/2^127 := by ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have ident : κ*(r*(F*L))/10^6 = F*κ*(r*L)/10^6 := by ring
    linarith only [limit,ident]
  linarith only [est,h1,heavyB,h2]

variable {B I K : Type} [Fintype B] [Fintype I] [Fintype K]

/-- Fix (A): `fromDrawsOffsetAdd3` without `hzero`, on the actual grid. -/
theorem fromDrawsOffsetA (P : _root_.Alias29.U2754.DigestP.Point) (cap heavy lin dOff F L : ℚ)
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
    t.tape.ev t.tape.mx ≤ Alt131.c + availableOff P dOff F L cap heavy lin w r/2^127 := by
  have hrp : ratio P ≠ 0 := (ratio_pos P).ne'
  obtain ⟨w0, hw0, rfl⟩ : ∃ w0 : ℚ, 0 < w0 ∧ ratio P * w0 = dOff :=
    ⟨dOff / ratio P, div_pos hdPos (ratio_pos P), by field_simp⟩
  let old : K → _root_.Alias29.Digest.Carry := fun _ _ _ _ _ _ => 0
  have hw : w ∈ tightTable := by
    change w ∈ AllRows.rows.map Prod.fst
    exact List.mem_map.mpr ⟨(w,r), h, rfl⟩
  have h1 := (windowRows w r h).1
  have hr := zero_le_one.trans h1
  have hdb' : ratio P * w0 ≤ ratio P * width := hdb
  have hle : w0 ≤ width := le_of_mul_le_mul_left hdb' (ratio_pos P)
  have hk : cutoff P / (ratio P * w0) = width / w0 := by
    unfold cutoff
    exact mul_div_mul_left _ _ hrp
  have hκ : 0 ≤ width/w0 - 1 := sub_nonneg.mpr ((one_le_div hw0).mpr hle)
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
  have heavyB : t.tape.ev other ≤ r*r*d/10^6/2^127 + Cap.F w := by
    refine excess.trans (add_le_add_left (div_le_div_of_nonneg_right ?_ (by positivity)) _)
    rw [sum_scale,mul_div_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ((big.aggregate w ν m old _ _ u).trans
      (c.total w r h hw ν m)) (ratio_pos P).le) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left high (mul_nonneg hr hr))
    rw [mul_left_comm (r*r),mul_add (r*r)]
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (le_mul_of_one_le_left (by norm_num) (by nlinarith)) _) (ratio_pos P).le
  have sB := billGrid g w r h ν m t.tape.toLaw x hw marg hw0 hle quoteDiag cellDiag
  have reg : t.tape.ev (bill (ratio P * w0) (liftScore x P)) + z ≤
      r*a/10^6 + (width/w0 - 1)*(r*(F*L))/10^6 := by
    rw [billAt_scale t.tape.toLaw x P hw0]
    exact reg_arith (ratio_pos P).le hr hκ sB diagL regular hz
  have joint := Reweighted.tape t.tape.toLaw ν (Moment.lit w0 x) w hw Census.tier
    (fun k => (m k).allowed) (fun k => (m k).weight) (g.test (Load.clipperAt w0)) (fun k => (m k).limits)
    (fun k u => census u _ _ _ _ (m k).hx (m k).ha (m k).hb (m k).hc (m k).hd)
    (g.good _ (Load.clipperAt_pos hw0)) (fun k => (m k).law) (fun k => (m k).exactRate)
    (marg _ (Load.clipperAt_zero hw0) (Load.clipperAt_pos hw0))
    (fun j l' ne => (localLaw.binaryAt w0 hw0 _ _ _ _ _ l j l' ne).le)
  have bound : t.tape.ev (sumAt (liftScore x P)) ≤ meanCap P lin r := first.trans (le_max_right _ _)
  have est := _root_.Short2755.Primary.RootGame.Alias29.measured t.tape.toLaw (ratio P * w0)
    (liftScore x P) hdPos (fun j i => mul_nonneg (ratio_pos P).le (nn j i)) (meanCap P lin r) bound
    (jointAt_scale t.tape.toLaw x P joint) t.tape.mx other z point
  have limit := poolCost (heavy := heavy) h1 total hd
  unfold availableOff
  rw [hk]
  exact close_arith est reg heavyB limit

#print axioms cutAt_scale
#print axioms feeAt_scale
#print axioms litAt_scale
#print axioms billAt_scale
#print axioms jointAt_scale
#print axioms fee_split_opt
#print axioms ordDiag_nn
#print axioms value_fee_split
#print axioms ordFee_nn
#print axioms sumFee_ordFee
#print axioms ordTable
#print axioms billOrdinary
#print axioms billGrid
#print axioms reg_arith
#print axioms close_arith
#print axioms fromDrawsOffsetA
end
end Short2755.Primary.RootGame.Alias29.Draw2754P

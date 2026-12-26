import Uniform2752FinalPJoinedOffsetAdd
import Uniform2754HeaderPScale
import Uniform2752FinalPWindowSched
import MomentMean
import Alias29Conditional
import Alias29Totals
import Alias29ContactsBill

/-! Statement and proofs; built by the lead before landing.

Module 4 of the additive chain: DISCHARGE of `hA` of `fromDrawsOffsetAdd` (Uniform2752FinalPJoinedOffsetAdd.lean, on main) from a
per-cell bound and one scalar table check. ADAPTED from `Moment.exactBill` (MomentMean.lean:16-26), `Draw2754P.bill_scale`
(Uniform2754HeaderPScale.lean:36), `Mixture.ordinary` (Alias29Conditional.lean:68), `Load.Grid.rescale` (Alias29Totals.lean:26) and
`Reentry.tableSplit`/`tableMono`/`tablePlus` (Alias29ContactsBill.lean:11-31). Namespace
`Short2755.Primary.RootGame.Alias29.Draw2754P`, scan point `P : DigestP.Point` (`P.K = 29*P.h`).

Definitions: `diagAt b v := (cut b v)^2/(4*b)`, `diagBill b x i := sum_j diagAt b (x j i)`, `diagFee p := p.value (diagAt width)`,
`ordDiag p := p.mu.ev (fun i => diagAt width (p.pre.amount (fun _ => 0) i))` (the diagonal of the ORDINARY part, `additional`/`extra`
set to 0), `repairFee p := p.repair`.
Steps (each a separate theorem; reused lemma in brackets):
(1) `diagLit` : `diagonal mu (lit b x)/(4*(b/2^127)) = mu.ev (diagBill b x)/2^127`, `0 < b` [`exactBill` pattern, diagonal half];
(2) `diagAt_scale`, `diagBill_scale` : `mu.ev (diagBill (cutoff P) (liftScore x P)) = ratio P * mu.ev (diagBill width x)`
    [`cut_scale`, `RootGame.mul`, as `bill_scale`];
(3) `diagOrdinary` : `mu.ev (diagBill width x) <= sum_i d.rate i * (d.b i).value (diagAt width)` for `d : Mixture mu x B`
    [`interchange`, `Mixture.covers`, as `Mixture.ordinary`]; `diagNN : 0 <= diagFee p`;
(3b) option (B), the split: `diagAt_split : diagAt b (e+s) <= diagAt b s + e` for `0 < b`, `0 <= e`, `0 <= s` (clip on the ordinary part,
    `additional` enters linearly), `diagFee_le : diagFee p <= ordDiag p + repairFee p`;
(4) `sumFee_split` (generic `Reentry.tableSplit`: `g.sumFee phi = tableCost (cellwise ev)`) and `diagTable`: under the NAMED per-cell
    hypothesis `cellDiag : forall k i, (g.dist k i).ev (fun b => ordDiag (g.cell k i b)) <= quoteDiag k i`,
    `g.sumFee diagFee <= tableCost quoteDiag + g.sumFee repairFee`; `diagGrid`: `mu.ev (diagBill width x) <= r * (tableCost quoteDiag +
    g.sumFee repairFee)` [`diagOrdinary`, `Load.Grid.rescale`, `diagTable`];
(5) `fromDrawsOffsetAdd2` : `fromDrawsOffsetAdd` with `hA` REPLACED by `quoteDiag : Fin 3 -> Fin 28 -> Q`, `cellDiag` and the scalar
    84-cell check `diagL : ratio P * (tableCost quoteDiag + g.sumFee repairFee) <= (F*L)/10^6`; same conclusion. The scalar form of
    `diagL` (not a per-cell inequality) is kept because `F*L` is one number; `g.sumFee repairFee` is the `additional` share
    (`= tableCost repairRate` for `actualGrid`, by `tableSplit`).

Option (B) was used, with a corrected split: the math worker's `max(c, A+B) <= max(c, A) + B` concerns the clip `Alt131.c` in `point`, not
the clip inside `cut`. For `cut` the valid split is `diagAt_split` (`C^2-c^2 = (C-c)(C+c) <= e*4b`, since `c <= C <= c+e` and `C+c <= 4b`).
Option (A) (leave `additional` inside `cut`) is what `diagFee` itself is; `diagFee_le` removes it.

Names checked against the extract: `exactBill`, `lit`, `cut`, `width`, `cut_scale`, `liftScore`, `cutoff`, `ratio`, `ratio_pos`, `cutoff_pos`,
`Mixture`, `Mixture.covers`, `Block.value`, `Block.repair`, `Load.Grid.rescale`/`sumFee`/`mixture`/`Marginal`, `diagonal`, `interchange`,
`RootGame.div/mul/add/mono`, `Reentry.tableCost/tableMono/tablePlus`, `Load.commonPrice`. Not verified (cannot build): the exact
unfolding behaviour of `unfold diagonal`/`field_simp` closers (`try ring` added), the `change` in `diagFee_le` (defeq of `Prefix.amount`),
and that `Alias29.S0`/`Mask` resolve under these `open`s. Name not found on main: `GridBase.lean` (`External.regular` was read through
Alias29ContactsGridBuild.lean only).

Constants that became functions of `P`: `cutoff P`, `ratio P`. Literals unchanged: `2^127`, `10^6`, `380688`, `2^40`, `2/10^16`, `512`,
`Alt131.c`, `width = 78/100`; `cap heavy lin` stay parameters.

Named hypotheses and 5713 status (none is acceptance-interval item 1 or 15): (a) as in `fromDrawsOffsetAdd` (`total`, `hd`, nu-law data,
`1 <= r`); (b) consumer data: `dOff`, `F`, `L`, `hdPos`, `quoteDiag`, `mean`, `regular`, `high`; (c) open at K = 5713: `cellDiag` (per-cell
`E[cut(width, X_ord)^2/(4 width)] <= quoteDiag`, a NEW obligation like the Excess/Mean per-cell ones), `diagL` (the 84-cell check),
`hdb : dOff <= cutoff P`. `hA` is no longer a hypothesis.

Joint satisfiability: take `quoteDiag k i := (g.dist k i).ev (fun b => ordDiag (g.cell k i b))` (so `cellDiag` is `le_rfl`) and
`F*L := 10^6 * ratio P * (tableCost quoteDiag + g.sumFee repairFee)`; the other hypotheses are those of `fromDrawsOffsetAdd`. -/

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

def diagAt (b v : ℚ) : ℚ := (cut b v)^2/(4*b)

def diagBill {I J : Type} [Fintype J] (b : ℚ) (x : J → I → ℚ) (i : I) : ℚ := ∑ j, diagAt b (x j i)

def diagFee (p : _root_.Short2755.Primary.RootGame.Alias29.Block) : ℚ := p.value (diagAt width)

def ordDiag (p : _root_.Short2755.Primary.RootGame.Alias29.Block) : ℚ :=
  p.μ.ev (fun i => diagAt width (p.pre.amount (fun _ => 0) i))

def repairFee (p : _root_.Short2755.Primary.RootGame.Alias29.Block) : ℚ := p.repair

theorem diagAt_nonneg {b : ℚ} (hb : 0 < b) (v : ℚ) : 0 ≤ diagAt b v :=
  div_nonneg (sq_nonneg _) (by linarith)

theorem diagAt_zero : diagAt width 0 = 0 := by
  have hw : (0:ℚ) < width := by decide +kernel
  have h2 : (0:ℚ) ≤ 2*width := by linarith
  simp [diagAt, cut, min_eq_left h2]

theorem diagNN (p : _root_.Short2755.Primary.RootGame.Alias29.Block) : 0 ≤ diagFee p := by
  unfold diagFee
  exact sum_nonneg fun i _ => mul_nonneg (p.μ.pos i)
    (diagAt_nonneg (by decide +kernel : 0 < width) _)

/-- Step (1). -/
theorem diagLit {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (μ : Law I) {b : ℚ} (hb : 0 < b)
    (x : J → I → ℚ) :
    diagonal μ (Moment.lit b x)/(4*(b/2^127)) = μ.ev (diagBill b x)/2^127 := by
  have hb' := hb.ne'
  unfold diagonal
  rw [←interchange,←RootGame.div,←RootGame.div]
  apply congrArg μ.ev
  funext i
  unfold diagBill diagAt Moment.lit
  rw [sum_div,sum_div]
  apply sum_congr rfl
  intro j _
  field_simp
  try ring

/-- Step (2), pointwise. -/
theorem diagAt_scale (P : _root_.Alias29.U2754.DigestP.Point) (v : ℚ) :
    diagAt (cutoff P) (ratio P*v) = ratio P * diagAt width v := by
  unfold diagAt
  rw [cut_scale P]
  unfold cutoff
  have h := (ratio_pos P).ne'
  have w : width ≠ 0 := by decide +kernel
  field_simp
  try ring

/-- Step (2). -/
theorem diagBill_scale {I J : Type} [Fintype I] [Fintype J] (μ : Law I) (x : J → I → ℚ)
    (P : _root_.Alias29.U2754.DigestP.Point) :
    μ.ev (diagBill (cutoff P) (liftScore x P)) = ratio P * μ.ev (diagBill width x) := by
  unfold diagBill liftScore
  simp only [diagAt_scale,←mul_sum,RootGame.mul]

/-- Step (3). -/
theorem diagOrdinary {I J B : Type} [Fintype I] [Fintype J] [Fintype B] {μ : Law I} {x : J → I → ℚ}
    (d : Mixture μ x B) :
    μ.ev (diagBill width x) ≤ ∑ i, d.rate i * (d.b i).value (diagAt width) := by
  have hw : 0 < width := by decide +kernel
  unfold diagBill
  rw [interchange μ (fun j i => diagAt width (x j i))]
  exact d.covers (diagAt width) diagAt_zero (fun _ _ => diagAt_nonneg hw _)

/-- Step (3b): `additional` split out of the clip. -/
theorem diagAt_split {b : ℚ} (hb : 0 < b) {e s : ℚ} (he : 0 ≤ e) (hs : 0 ≤ s) :
    diagAt b (e+s) ≤ diagAt b s + e := by
  unfold diagAt cut
  have h4 : 0 < 4*b := by linarith
  have hC : min (e+s) (2*b) ≤ min s (2*b) + e := by
    rcases le_total s (2*b) with h | h
    · rw [min_eq_left h]; linarith [min_le_left (e+s) (2*b)]
    · rw [min_eq_right h]; linarith [min_le_right (e+s) (2*b)]
  have hc0 : 0 ≤ min s (2*b) := le_min hs (by linarith)
  have hcC : min s (2*b) ≤ min (e+s) (2*b) := min_le_min (by linarith) le_rfl
  have hC2 : min (e+s) (2*b) ≤ 2*b := min_le_right _ _
  have hc2 : min s (2*b) ≤ 2*b := min_le_right _ _
  have prod : (min (e+s) (2*b) - min s (2*b)) * (min (e+s) (2*b) + min s (2*b)) ≤ e*(4*b) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) he
  have key : (min (e+s) (2*b))^2 ≤ (min s (2*b))^2 + e*(4*b) := by
    have : (min (e+s) (2*b))^2 - (min s (2*b))^2 =
        (min (e+s) (2*b) - min s (2*b)) * (min (e+s) (2*b) + min s (2*b)) := by ring
    linarith
  calc (min (e+s) (2*b))^2/(4*b) ≤ ((min s (2*b))^2 + e*(4*b))/(4*b) :=
        div_le_div_of_nonneg_right key h4.le
    _ = (min s (2*b))^2/(4*b) + e := by rw [add_div,mul_div_assoc,div_self h4.ne',mul_one]

theorem diagFee_le (p : _root_.Short2755.Primary.RootGame.Alias29.Block) :
    diagFee p ≤ ordDiag p + repairFee p := by
  unfold diagFee ordDiag repairFee
  have hw : 0 < width := by decide +kernel
  have sp : ∀ i, 0 ≤ p.pre.amount (fun _ => 0) i := fun i =>
    add_nonneg le_rfl (sum_nonneg fun j _ => mul_nonneg (p.pre.pos j) (p.pre.obs j i))
  have dec : ∀ i, p.pre.amount p.extra i = p.extra i + p.pre.amount (fun _ => 0) i := by
    intro i
    change p.extra i + ∑ j, p.pre.x j * p.pre.g j i =
      p.extra i + (0 + ∑ j, p.pre.x j * p.pre.g j i)
    rw [zero_add]
  unfold _root_.Short2755.Primary.RootGame.Alias29.Block.value
    _root_.Short2755.Primary.RootGame.Alias29.Block.repair
  rw [←RootGame.add]
  apply RootGame.mono
  intro i
  rw [dec i]
  exact (diagAt_split hw (p.extraPos i) (sp i)).trans_eq (add_comm _ _)

/-- Step (4), generic `Reentry.tableSplit`. -/
theorem sumFee_split {B : Type} [Fintype B] (g : Load.Grid B)
    (φ : _root_.Short2755.Primary.RootGame.Alias29.Block → ℚ) :
    g.sumFee φ = Reentry.tableCost (fun k i => (g.dist k i).ev fun b => φ (g.cell k i b)) := by
  unfold Load.Grid.sumFee Reentry.tableCost
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [Law.ev, mul_sum]
  try (apply sum_congr rfl; intro b _; exact mul_assoc _ _ _)

/-- Step (4): the per-cell bound `cellDiag` gives the table bound. -/
theorem diagTable {B : Type} [Fintype B] (g : Load.Grid B) (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : ∀ k i, (g.dist k i).ev (fun b => ordDiag (g.cell k i b)) ≤ quoteDiag k i) :
    g.sumFee diagFee ≤ Reentry.tableCost quoteDiag + g.sumFee repairFee := by
  rw [sumFee_split g diagFee,sumFee_split g repairFee,←Reentry.tablePlus]
  refine Reentry.tableMono fun k i => ?_
  have m := RootGame.mono (g.dist k i) (f := fun b => diagFee (g.cell k i b))
    (g := fun b => ordDiag (g.cell k i b) + repairFee (g.cell k i b)) (fun b => diagFee_le _)
  have e := RootGame.add (g.dist k i) (fun b => ordDiag (g.cell k i b))
    (fun b => repairFee (g.cell k i b))
  beta_reduce at m e
  linarith only [m,e,cellDiag k i]

/-- Step (4), for the grid mixture. -/
theorem diagGrid {X K B I : Type} [Fintype X] [DecidableEq X] [Fintype K] [Fintype B] [Fintype I]
    (g : Load.Grid B) (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows)
    (ν : Law K) (m : K → Mask X) (μ : Law I) (x : _root_.Alias29.S0 X → I → ℚ)
    (hw : w ∈ tightTable) (marg : g.Marginal w ν m μ x)
    (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : ∀ k i, (g.dist k i).ev (fun b => ordDiag (g.cell k i b)) ≤ quoteDiag k i) :
    μ.ev (diagBill width x) ≤ r * (Reentry.tableCost quoteDiag + g.sumFee repairFee) :=
  ((diagOrdinary (g.mixture w ν m μ x hw marg)).trans (g.rescale w r h diagFee diagNN)).trans
    (mul_le_mul_of_nonneg_left (diagTable g quoteDiag cellDiag)
      (zero_le_one.trans (windowRows w r h).1))

variable {B I K : Type} [Fintype B] [Fintype I] [Fintype K]

/-- Step (5): `fromDrawsOffsetAdd` with `hA` replaced by `cellDiag` and the scalar check `diagL`. -/
theorem fromDrawsOffsetAdd2 (P : _root_.Alias29.U2754.DigestP.Point) (cap heavy lin dOff F L : ℚ)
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
    (diagL : ratio P*(Reentry.tableCost quoteDiag + g.sumFee repairFee) ≤ (F*L)/10^6)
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
  let old : K → _root_.Alias29.Digest.Carry := fun _ _ _ _ _ _ => 0
  have hw : w ∈ tightTable := by
    change w ∈ AllRows.rows.map Prod.fst
    exact List.mem_map.mpr ⟨(w,r), h, rfl⟩
  have h1 := (windowRows w r h).1
  have hr := zero_le_one.trans h1
  have l := (replay_iff P localLaw w ν m _ _ carry old).mp ordinary
  have marg := localLaw.marginal w ν m t.tape.toLaw x l
  have s3 : t.tape.toLaw.ev (diagBill width x) ≤
      r * (Reentry.tableCost quoteDiag + g.sumFee repairFee) :=
    diagGrid g w r h ν m t.tape.toLaw x hw marg quoteDiag cellDiag
  have hA : diagonal t.tape.toLaw (Moment.lit (cutoff P) (liftScore x P))/(4*((cutoff P)/2^127)) ≤
      r*(F*L)/(10^6*2^127) := by
    rw [diagLit t.tape.toLaw (cutoff_pos P) (liftScore x P),diagBill_scale]
    have s4 : ratio P * t.tape.toLaw.ev (diagBill width x) ≤ r*(F*L)/10^6 := by
      calc ratio P * t.tape.toLaw.ev (diagBill width x) ≤
            ratio P * (r * (Reentry.tableCost quoteDiag + g.sumFee repairFee)) :=
            mul_le_mul_of_nonneg_left s3 (ratio_pos P).le
        _ = r * (ratio P * (Reentry.tableCost quoteDiag + g.sumFee repairFee)) := by ring
        _ ≤ r * ((F*L)/10^6) := mul_le_mul_of_nonneg_left diagL hr
        _ = r*(F*L)/10^6 := by ring
    have e : r*(F*L)/(10^6*2^127) = (r*(F*L)/10^6)/2^127 := by rw [div_div]
    rw [e]
    exact div_le_div_of_nonneg_right s4 (by positivity)
  exact fromDrawsOffsetAdd P cap heavy lin dOff F L t h low edge x total hd hdPos hdb hA nn ν m g localLaw
    carry ordinary mean other z reserve hz point regular c high big y large excess he p pay

#print axioms diagLit
#print axioms diagAt_scale
#print axioms diagBill_scale
#print axioms diagOrdinary
#print axioms diagAt_split
#print axioms diagFee_le
#print axioms sumFee_split
#print axioms diagTable
#print axioms diagGrid
#print axioms fromDrawsOffsetAdd2
end
end Short2755.Primary.RootGame.Alias29.Draw2754P

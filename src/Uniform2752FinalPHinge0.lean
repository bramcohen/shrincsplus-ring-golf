import Uniform2752FinalPWindow2A
import Uniform2752DrawPInstance
import Uniform2754HeaderLedger
set_option autoImplicit false
/-! The hinge `max 0 (ratio P * v - base)` of the window budget is priced at the reference point
`P0`: it is bounded pointwise by `ratio P` times the grid fee of `Moment.width`, hence its grid sum
by `ratio P * sumFee directFee`, which the repriced ledger bounds. The only numeric facts are the
comparisons of `Kt/K_MSG * (78/100)` and `(Kt+1)/K_MSG * (78/100)` with the base: the domination `ratio P * width <= base` holds exactly for `P.K <= Kt` (`dom_of_K_le`, `dom_fails`), so the elementary bound on the hinge reaches only that far along the scan; beyond it the hinge price is a genuine input. `excess_P0` is conditional on the ledger hypothesis `Fits room`, as `Ledger2754.forecast` is. -/
namespace Short2755.Primary.RootGame.Alias29.External.Final2752P
open Short2755.Primary.RootGame.Alias29.External.Final2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch
open _root_.Alias29.U2754.Digest (Place)
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail
open Reentry
open Final2754
open _root_.Short2755.Primary.Grid.Join.Measure

/-- The grid fee is nonnegative and at least `x - b`, for every `x`. -/
theorem hinge_fee_aux {b x : ℚ} (hb : 0 < b) :
    0 ≤ Moment.fee b x ∧ x - b ≤ Moment.fee b x := by
  have hb' : b ≠ 0 := hb.ne'
  unfold Moment.fee Moment.cut
  rcases le_total x (2*b) with lo | hi
  · rw [min_eq_left lo]
    have h0 : 0 ≤ x^2/(4*b) := div_nonneg (sq_nonneg _) (by linarith)
    have h1 : x^2/(4*b) - (x - b) = (x - 2*b)^2/(4*b) := by
      field_simp <;> ring
    have h2 : 0 ≤ (x - 2*b)^2/(4*b) := div_nonneg (sq_nonneg _) (by linarith)
    constructor <;> linarith
  · rw [min_eq_right hi]
    have h1 : (2*b)^2/(4*b) = b := by
      field_simp <;> ring
    rw [h1]
    constructor <;> linarith

/-- Pointwise: the hinge is at most `s` times the fee of `Moment.width`. -/
theorem hinge_le_fee {s : ℚ} (hs : 0 ≤ s) (hsb : s * Moment.width ≤ Short2755.Primary.base)
    (v : ℚ) :
    max 0 (s * v - Short2755.Primary.base) ≤ s * Moment.fee Moment.width v := by
  have hw : 0 < Moment.width := by norm_num [Moment.width]
  obtain ⟨h0, h1⟩ := hinge_fee_aux (x := v) hw
  have h2 := mul_le_mul_of_nonneg_left h1 hs
  rw [mul_sub] at h2
  exact max_le (mul_nonneg hs h0) (by linarith)

/-- Blockwise: the hinge value is at most `s` times the value of the fee of `Moment.width`. -/
theorem block_hinge_le {s : ℚ} (hs : 0 ≤ s) (hsb : s * Moment.width ≤ Short2755.Primary.base)
    (p : Block) :
    p.value (fun v => max 0 (s * v - Short2755.Primary.base)) ≤
      s * p.value (Moment.fee Moment.width) := by
  unfold Block.value
  calc p.μ.ev (fun i => max 0 (s * p.pre.amount p.extra i - Short2755.Primary.base))
      ≤ p.μ.ev (fun i => s * Moment.fee Moment.width (p.pre.amount p.extra i)) :=
        RootGame.mono p.μ (fun i => hinge_le_fee hs hsb _)
    _ = s * p.μ.ev (fun i => Moment.fee Moment.width (p.pre.amount p.extra i)) :=
        RootGame.mul p.μ s _

/-- The weights of `sumFee` are nonnegative, so `sumFee` is monotone in the test. -/
theorem sumFee_mono {B : Type} [Fintype B] (g : Load.Grid B) {φ ψ : Block → ℚ}
    (h : ∀ p, φ p ≤ ψ p) : g.sumFee φ ≤ g.sumFee ψ := by
  unfold Load.Grid.sumFee
  apply sum_le_sum
  intro u _
  have hc : 0 ≤ Load.commonPrice u.1 u.2.1 := by
    unfold Load.commonPrice Load.common
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (by positivity))
  exact mul_le_mul_of_nonneg_left (h _) (mul_nonneg hc (Law.pos _ _))

theorem sumFee_scale {B : Type} [Fintype B] (g : Load.Grid B) (s : ℚ) (φ : Block → ℚ) :
    g.sumFee (fun p => s * φ p) = s * g.sumFee φ := by
  unfold Load.Grid.sumFee
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  ring

/-- The hinge sum on any grid is at most `s` times its direct fee sum. -/
theorem hinge_sumFee {B : Type} [Fintype B] (g : Load.Grid B) {s : ℚ} (hs : 0 ≤ s)
    (hsb : s * Moment.width ≤ Short2755.Primary.base) :
    g.sumFee (fun p => p.value (fun v => max 0 (s * v - Short2755.Primary.base))) ≤
      s * g.sumFee Load.directFee := by
  calc g.sumFee (fun p => p.value (fun v => max 0 (s * v - Short2755.Primary.base)))
      ≤ g.sumFee (fun p => s * p.value (Moment.fee Moment.width)) :=
        sumFee_mono g (fun p => block_hinge_le hs hsb p)
    _ = s * g.sumFee (fun p => p.value (Moment.fee Moment.width)) := sumFee_scale g s _
    _ ≤ s * g.sumFee Load.directFee :=
        mul_le_mul_of_nonneg_left (sumFee_mono g (fun p => Block.best p)) hs

/-- Domination range: the hinge slope times the width stays below the base for `K <= Kt`, where `Kt` is any
threshold with `hb` (in the 2,754 file `Kt = 5013`, the exact threshold being `base*K_MSG*100/78 = 5013.27...`;
`hb` was a `decide +kernel` fact there and is now an input). -/
theorem dom_of_K_le (Kt : ℕ) (hb : (Kt:ℚ)/(Alt131.K_MSG:ℚ) * (78/100) ≤ Alt131.c * 2^127)
    (P : _root_.Alias29.U2754.DigestP.Point) (h : P.K ≤ Kt) :
    Draw2754P.ratio P * Moment.width ≤ Short2755.Primary.base := by
  have hw : Moment.width = 78/100 := by norm_num [Moment.width]
  have hK : (P.K : ℚ) ≤ Kt := by exact_mod_cast h
  rw [hw, Draw2752P.base_eq]
  unfold Draw2754P.ratio
  rw [← Draw2754P.kmsg]
  refine le_trans ?_ hb
  have hm : (0:ℚ) < Alt131.K_MSG := by
    have := Draw2754P.kmsg
    rw [this]; norm_num
  gcongr

/-- Beyond the range the hinge slope times the width exceeds the base (`K >= Kt + 1`), given `hb`. -/
theorem dom_fails (Kt : ℕ) (hb : Alt131.c * 2^127 < ((Kt+1:ℕ):ℚ)/(Alt131.K_MSG:ℚ) * (78/100))
    (P : _root_.Alias29.U2754.DigestP.Point) (h : Kt + 1 ≤ P.K) :
    Short2755.Primary.base < Draw2754P.ratio P * Moment.width := by
  have hw : Moment.width = 78/100 := by norm_num [Moment.width]
  have hK : ((Kt+1:ℕ) : ℚ) ≤ P.K := by exact_mod_cast h
  rw [hw, Draw2752P.base_eq]
  unfold Draw2754P.ratio
  rw [← Draw2754P.kmsg]
  refine lt_of_lt_of_le hb ?_
  have hm : (0:ℚ) < Alt131.K_MSG := by
    have := Draw2754P.kmsg
    rw [this]; norm_num
  gcongr

/-- The excess at the reference point.  `Draw2754.reprice` (which read the 2,754 ledger `Fits`) is replaced by the one
inequality it contributed (`hreg`), with the adjusted regular charge `adj` and header reserve `hr` as parameters; the
point `P0` lies below the hinge threshold by `hK`. -/
theorem excess_P0 {adj hr : ℚ} (Kt : ℕ) (hb : (Kt:ℚ)/(Alt131.K_MSG:ℚ) * (78/100) ≤ Alt131.c * 2^127)
    (hK : Draw2754P.Instance.P0.K ≤ Kt)
    (hreg : Draw2754P.ratio Draw2754P.Instance.P0 * Reentry.actualGrid.sumFee Load.directFee + hr ≤ adj/10^6) :
    Reentry.actualGrid.sumFee (fun p => p.value
      (fun v => max 0 (Draw2754P.ratio Draw2754P.Instance.P0 * v - Short2755.Primary.base))) ≤
      (adj - hr*10^6)/10^6 := by
  have key := hinge_sumFee Reentry.actualGrid
    (Draw2754P.ratio_pos Draw2754P.Instance.P0).le
    (dom_of_K_le Kt hb _ hK)
  have e : Draw2754P.ratio Draw2754P.Instance.P0 * Reentry.actualGrid.sumFee Load.directFee ≤
      adj/10^6 - hr := by
    linarith
  have e2 : (adj - hr*10^6)/10^6 = adj/10^6 - hr := by ring
  rw [e2]
  exact key.trans e

#print axioms excess_P0
end
end Short2755.Primary.RootGame.Alias29.External.Final2752P

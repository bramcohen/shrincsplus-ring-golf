import Uniform2752FinalPWindow2A
import Uniform2752FinalPTail
import Uniform2752FinalPInsert
import Uniform2752FinalPMeanOK4
import Uniform2752FinalPWindow
set_option autoImplicit false
/-! The mean condition of the parametric window at a scan point `P` in the interval, derived
from the budget: the pointwise bound with the clipped lifted scores, the expectation split, the
tail, the off-diagonal, the heavy and the header bounds, and the pooled-cost algebra. -/
namespace Short2755.Primary.RootGame.Alias29.External.Final2752P
open Short2755.Primary.RootGame.Alias29.External.Final2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
variable {S : _root_.Short2755.Primary.RootGame.Alias29.External.Final2752P.ScanSheet}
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

theorem mean_ok {P : _root_.Alias29.U2754.DigestP.Point} {I K : Type} [Fintype I] [Fintype K]
    {q : ℕ} {p : ℚ} (hK : InScan S P) {L M B : ℚ} (b : WindowBudget2 S P L M B)
    (u : Window P I K q p) :
    u.trial.tape.ev u.trial.tape.mx ≤
      Alt131.c + (Draw2754P.pooled S.total S.heavyCap u.rate + Cap.F u.row * 2^127)/2^127 := by
  have hw : u.row ∈ tightTable := by
    change u.row ∈ AllRows.rows.map Prod.fst
    exact List.mem_map.mpr ⟨(u.row, u.rate), u.entry, rfl⟩
  have h1 : 1 ≤ u.rate := b.rate_ge u.row u.rate u.entry
  have hr : 0 ≤ u.rate := zero_le_one.trans h1
  have hF : 0 ≤ Cap.F u.row := fire_nonneg u.row hw
  have hR0 : 0 ≤ headerReserveP S P := by
    unfold headerReserveP
    positivity
  have hG0 : (0:ℚ) ≤ 2^127 := by positivity
  have hb : Short2755.Primary.base = Alt131.c * 2^127 := Draw2752P.base_eq
  -- pointwise bound
  have pt : ∀ i, u.trial.tape.mx i ≤ Alt131.c +
      (∑ j, max 0 (Draw2754P.ratio P * u.x j i - Short2755.Primary.base)) / 2^127 +
      ((sumAt (Moment.lit (Draw2754P.cutoff P) (Draw2754P.liftScore u.x P)) i)^2 -
        ∑ j, ((Moment.lit (Draw2754P.cutoff P) (Draw2754P.liftScore u.x P)) j i)^2) /
          (2*Alt131.c) +
      (sumAt (Draw2754P.liftScore u.y P) i + sumAt u.e i) / 2^127 := by
    intro i
    have s := Draw2752P.step_one Alt131.c (2^127) Draw2752P.c_pos (by positivity)
      (fun j => Draw2754P.liftScore u.x P j i)
      (fun j => Moment.lit (Draw2754P.cutoff P) (Draw2754P.liftScore u.x P) j i)
      (fun j => mul_nonneg (Draw2754P.ratio_pos P).le (u.nn j i))
      (fun j => Draw2752P.hV_ok P hK u.x i j)
    have s' : max Alt131.c (sumAt (Draw2754P.liftScore u.x P) i / 2^127) ≤ Alt131.c +
        (∑ j, max 0 (Draw2754P.ratio P * u.x j i - Short2755.Primary.base)) / 2^127 +
        ((sumAt (Moment.lit (Draw2754P.cutoff P) (Draw2754P.liftScore u.x P)) i)^2 -
          ∑ j, ((Moment.lit (Draw2754P.cutoff P) (Draw2754P.liftScore u.x P)) j i)^2) /
            (2*Alt131.c) := by
      rw [hb]
      exact s
    linarith [u.point i, s']
  -- expectation split
  have hsplit : ∀ T R Y E : I → ℚ, u.trial.tape.ev (fun i => Alt131.c + T i / 2^127 + R i +
      (Y i + E i) / 2^127) =
      Alt131.c + u.trial.tape.ev T / 2^127 + u.trial.tape.ev R +
        (u.trial.tape.ev Y + u.trial.tape.ev E) / 2^127 := by
    intro T R Y E
    simp only [RootGame.add, RootGame.div, RootGame.const] <;> ring
  have hev := RootGame.mono u.trial.tape.toLaw pt
  rw [hsplit] at hev
  -- the four bounds
  have tail := Draw2752P.tail_bound P u.row u.rate u.entry hr u.ν u.m u.carry Reentry.actualGrid
    Reentry.actualLaw u.trial.tape.toLaw u.x u.ordinary L Draw2752P.base_nonneg b.excess
  have comb := Draw2752P.combine_C P u.row u.rate u.entry u.ν u.m u.carry Reentry.actualGrid
    Reentry.actualLaw u.trial.tape.toLaw u.x u.nn u.ordinary M b.mean
  have hy := heavy_scaled P u.row u.rate u.entry h1 u.ν u.m u.carry u.trial.tape.toLaw u.y B
    b.heavy u.large
  have hz := header_live S P u.row hw u.rate h1 u.ν u.m u.carry u.trial.tape.toLaw u.e u.hdr
  have hcomb : u.trial.tape.ev (fun i =>
      ((sumAt (Moment.lit (Draw2754P.cutoff P) (Draw2754P.liftScore u.x P)) i)^2 -
        ∑ j, ((Moment.lit (Draw2754P.cutoff P) (Draw2754P.liftScore u.x P)) j i)^2) /
          (2*Alt131.c)) ≤ (u.rate^2 * PiM M / 10^6) / 2^127 := by
    rw [div_div]
    exact comb
  -- pooled-cost algebra
  have hW : u.rate * (L/10^6) + u.rate^2 * PiM M / 10^6 + u.rate * u.rate * (B/10^6) +
      u.rate * headerReserveP S P ≤ Draw2754P.pooled S.total S.heavyCap u.rate := by
    unfold Draw2754P.pooled
    have a2 := mul_nonneg hr (sub_nonneg.mpr b.total)
    have a3 := mul_nonneg (sub_nonneg.mpr b.hd) (mul_nonneg hr (sub_nonneg.mpr h1))
    nlinarith [a2, a3]
  have hsum : u.trial.tape.ev (fun i => ∑ j, max 0 (Draw2754P.ratio P * u.x j i -
        Short2755.Primary.base)) / 2^127 +
      u.trial.tape.ev (fun i =>
        ((sumAt (Moment.lit (Draw2754P.cutoff P) (Draw2754P.liftScore u.x P)) i)^2 -
          ∑ j, ((Moment.lit (Draw2754P.cutoff P) (Draw2754P.liftScore u.x P)) j i)^2) /
            (2*Alt131.c)) +
      (u.trial.tape.ev (sumAt (Draw2754P.liftScore u.y P)) + u.trial.tape.ev (sumAt u.e)) /
        2^127 ≤ Draw2754P.pooled S.total S.heavyCap u.rate / 2^127 := by
    have g1 := div_le_div_of_nonneg_right tail hG0
    have g3 := div_le_div_of_nonneg_right (add_le_add hy hz) hG0
    have g4 := div_le_div_of_nonneg_right hW hG0
    have e : (u.rate * (L/10^6) + u.rate^2 * PiM M / 10^6 + u.rate * u.rate * (B/10^6) +
        u.rate * headerReserveP S P) / 2^127 =
        u.rate * (L/10^6) / 2^127 + (u.rate^2 * PiM M / 10^6) / 2^127 +
          (u.rate * u.rate * (B/10^6) + u.rate * headerReserveP S P) / 2^127 := by
      ring
    linarith [g1, g3, g4, e, hcomb]
  have hFG : Cap.F u.row * 2^127 / 2^127 = Cap.F u.row :=
    mul_div_cancel_right₀ _ (by positivity)
  have hsplit2 : (Draw2754P.pooled S.total S.heavyCap u.rate + Cap.F u.row * 2^127)/2^127 =
      Draw2754P.pooled S.total S.heavyCap u.rate / 2^127 + Cap.F u.row := by
    rw [add_div, hFG]
  rw [hsplit2]
  linarith [hev, hsum, hF]

#print axioms mean_ok
end
end Short2755.Primary.RootGame.Alias29.External.Final2752P
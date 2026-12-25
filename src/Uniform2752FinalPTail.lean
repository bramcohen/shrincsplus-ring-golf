import Uniform2754FinalPMeanOK3
import Uniform2752FinalPMeanOK4
/-! Statement and proofs; built by the lead before landing.

The tail step of the window mean at a scan point `P`: the positive part of the lifted raw score over the cap, summed
over the places, is paid by the grid test `H v = max 0 (ratio P * v - base)` applied to one raw block amount
(`tail_bound`). The replay is for the raw score `x`; the lifted value enters only inside the test.

Parameters: the scan point `P` is a parameter of `tail_bound`. This module has no dependence on the scan interval:
no hypothesis `InScanH H P` appears, so there is no upper end `H` and no `K = 5713` corollary is needed (the statement
holds at every `P`). `base_eq`, `base_nonneg`, `block_value_nonneg` do not depend on the scan point.

Named hypotheses remaining: only the premises of `tail_bound` (`hr`, `hC`, `hL`, the replay `ordinary`).

Literals that are not functions of `K`: `512`, `10^6`, `2^127`.

Joint satisfiability: `hC` is `base_nonneg`, `hr` holds for the rows of `AllRows.rows`, and `hL` is the grid bound of the
module it feeds; none of them mentions `K`.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.DigestP ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

theorem base_eq : Short2755.Primary.base = Alt131.c * 2^127 := rfl

theorem base_nonneg : 0 ≤ Short2755.Primary.base := by
  rw [base_eq]
  exact mul_nonneg c_pos.le (by positivity)

/-- A nonnegative test has nonnegative block value. -/
theorem block_value_nonneg (H : ℚ → ℚ) (hH : ∀ v, 0 ≤ H v) :
    ∀ p : Block, 0 ≤ p.value H := by
  intro p
  unfold Block.value Law.ev
  exact sum_nonneg fun i _ => mul_nonneg (Law.pos ..) (hH _)

theorem tail_bound {B I K : Type} [Fintype B] [Fintype I] [Fintype K]
    (P : _root_.Alias29.U2754.DigestP.Point) (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows)
    (hr : 0 ≤ r) (ν : Law K) (m : K → Mask (Fin 512))
    (t : K → _root_.Alias29.U2754.DigestP.Carry P)
    (g : Load.Grid B) (localLaw : Load.TableLaw g) (μ : Law I) (x : Place → I → ℚ)
    (ordinary : Draw2754P.replay P localLaw w ν m μ x t) (L : ℚ)
    (hC : 0 ≤ Short2755.Primary.base)
    (hL : g.sumFee (fun p => p.value
      (fun v => max 0 (Draw2754P.ratio P * v - Short2755.Primary.base))) ≤ L/10^6) :
    μ.ev (fun i => ∑ j, max 0 (Draw2754P.ratio P * x j i - Short2755.Primary.base)) ≤
      r * (L/10^6) := by
  let old : K → _root_.Alias29.Digest.Carry := fun _ _ _ _ _ _ => 0
  have hw : w ∈ tightTable := by
    change w ∈ AllRows.rows.map Prod.fst
    exact List.mem_map.mpr ⟨(w,r), h, rfl⟩
  have l := (replay_iff P localLaw w ν m _ _ t old).mp ordinary
  have marg := localLaw.marginal w ν m μ x l
  let mix := g.mixture w ν m μ x hw marg
  let H : ℚ → ℚ := fun v => max 0 (Draw2754P.ratio P * v - Short2755.Primary.base)
  have h0 : H 0 = 0 := by
    simp only [H, mul_zero, zero_sub]
    exact max_eq_left (neg_nonpos.mpr hC)
  have nn : ∀ p : Block, 0 ≤ p.value H :=
    block_value_nonneg H fun v => le_max_left ..
  have hL' : g.sumFee (fun p => p.value H) ≤ L/10^6 := hL
  rw [Short2755.Primary.RootGame.interchange μ (fun j i => H (x j i))]
  exact ((mix.covers H h0 (fun _ _ => le_max_left ..)).trans
    (g.rescale w r h (fun p => p.value H) nn)).trans (mul_le_mul_of_nonneg_left hL' hr)

#print axioms base_nonneg
#print axioms block_value_nonneg
#print axioms tail_bound
end
end Short2755.Primary.RootGame.Alias29.Draw2754P

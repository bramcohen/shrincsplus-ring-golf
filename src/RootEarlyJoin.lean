import RootEarlyPrice
import RootGameFinish
namespace Short2755.Primary.RootGame
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open Grid.Join.CoverageSplit.RootInactive (both pooled kept room)
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
variable {w : Row} {x : J → I → ℚ}

theorem charge {μ : Law I} (hw : w ∈ tightTable)
    (law : Counts μ w x) (hn : ∀ j i, 0 ≤ x j i)
    (hb : both w price ≤ Flex.budget w) :
    μ.ev (fun i => (sumAt x i)^2) ≤
      306/1000*(w.second*scale^2) + both w spill + pairs μ x := by
  have hp := law price (by simp [price,clip,min_eq_left (show (0:ℚ) ≤ 2*d .equal by decide +kernel)])
    (fun v _ => add_nonneg (sub_nonneg.mpr (min_le_left _ _))
      (div_nonneg (sq_nonneg _) (by have := (repricing .equal).1; positivity)))
  have hs := law spill (by simp [spill]) (fun v hv => mul_nonneg hv (le_max_left _ _))
  rw [square]
  apply add_le_add_left
  have h := mono μ (f:=fun i => ∑ j, (x j i)^2)
    (g:=fun i => (cutoff+2)*(∑ j, price (x j i)) + ∑ j, spill (x j i)) (by
      intro i
      rw [mul_sum,←sum_add_distrib]
      exact sum_le_sum fun j _ => byPrice _ (hn j i))
  rw [add,mul,interchange] at h
  exact h.trans (add_le_add ((mul_le_mul_of_nonneg_left (hp.trans hb)
    (by unfold cutoff; positivity)).trans (allowance w hw)) hs)

theorem earlyFromPool {q : ℕ} (a : Trial I q) (hw : w ∈ tightTable)
    (law : Counts a.tape.toLaw w x) (hn : ∀ j i, 0 ≤ x j i)
    {plan : Ledger.Combined.Plan} {z : ℚ} (hz : 0 ≤ z) (num : bounded w plan z)
    (b : I → ℚ)
    (cover : ∀ i, (a.earlyScore i)^2 * scale^2 ≤ (sumAt x i)^2 + b i)
    (rest : both w spill + pairs a.tape.toLaw x + a.tape.ev b ≤
      694/1000*(w.second*scale^2)) :
    a.tape.ev (fun i => (a.earlyScore i)^2) ≤ w.second := by
  have hp := (add_le_add (add_le_add (Ledger.Combined.compare w plan).2
    (RootInactive.cut w hw price (fun _ _ h => Flex.fullIncrement h))) le_rfl).trans num.2
  have h := charge hw law hn ((le_add_of_nonneg_right hz).trans hp)
  have r := mono a.tape.toLaw cover
  simp only [fun i => mul_comm ((a.earlyScore i)^2) (scale^2),add,mul] at r
  apply le_of_mul_le_mul_left _ (show 0 < scale^2 by have := scale_pos; positivity)
  linarith only [h,r,rest]
#print axioms earlyFromPool
end
end Short2755.Primary.RootGame

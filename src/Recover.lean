import Center
namespace Short2755.Primary.RootGame.Recover
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open _root_.Short2755.Primary.Grid.Join.Measure
open Gain AllRows
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 10000

-- Keep the same spill test. Charge the truncated diagonal at the actual price cap.
def cap (w : Row) : ℚ := if w.cap = 1024 then 10704/10^6 else priceCap w
def effective (w : Row) : ℚ := if w.cap = 1024 then 10599/10^6 else priceCap w
def adjust (w : Row) : Row := {w with
  second := if w.cap = 1024 then (884/1000)*w.second else w.second
  theta := if w.cap = 1024 then (666/1000)*w.theta else w.theta}
def costAt (w : Row) (v : ℚ) := biasFactor *
  (tier*(v+early131 (adjust w))+half131+Windows.residual/w.lo)+floorQ/w.lo

theorem numbers (w : Row) (hw : w ∈ tightTable) :
    (cutoff+2)*cap w + 694/1000*(w.second*scale^2) ≤ (adjust w).second*scale^2 ∧
    cap w ≤ Flex.budget w ∧ 0 ≤ Gain.hazard w (effective w) ∧ Gain.hazard w (effective w) ≤ 1/2 ∧
    arg w (effective w) ≤ 1 ∧ 3*Alt131.c ≤ 5*rate w (effective w) ∧
    Primary.allowance*costAt w (rate w (effective w)) ≤ aim/2^127 ∧ OK .equal (adjust w) := by
  by_cases h : w.cap = 1024
  · have e : w = tightG := by
      simp [tightTable] at hw
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | exfalso; revert h; decide +kernel
    rw [e]
    unfold OK
    decide +kernel
  have e : adjust w = w := by simp [adjust,h]
  have t : tune w = w := by simp [tune,h]
  have c : cap w = priceCap w := if_neg h
  obtain ⟨u,v,x,y,z,g⟩ := validRows w hw
  rw [e,c,show effective w = priceCap w from if_neg h]
  refine ⟨?_,u,v,x,y,z,?_,checked .equal w hw⟩
  · have a := mul_le_mul_of_nonneg_left u (show 0 ≤ cutoff+2 by unfold cutoff; positivity)
    linarith only [a,RootGame.allowance w hw]
  · unfold costAt
    rw [e]
    simpa only [Gain.bill,t] using g

theorem projectCap (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    r * (10704/10^6) ≤ cap w := by
  simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
#print axioms numbers
#print axioms projectCap
end
end Short2755.Primary.RootGame.Recover

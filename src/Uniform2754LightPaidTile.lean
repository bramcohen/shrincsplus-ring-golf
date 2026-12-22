import Uniform2754LightFirstTotal
import Uniform2754LightPaidPrefix

/-! UNTESTED. Count all widths before consulting the first source.
One price comparison covers every width with a positive count. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace TicketInputs

def firstCountAt (A : TicketInputs) (i : Fin 3) (w : Window) :=
  A.ordinary i 6 w + A.wild i 6 w.k

def paidTile (A : TicketInputs) (q : ℕ) (cache : Window → ℕ) (k x : ℕ) :=
  (List.range (q-k-x+1)).all fun y =>
  (List.range (q-k-x-y+1)).all fun z =>
  (List.range (min x 1+1)).all fun a =>
  (List.range (min y 1+1)).all fun b =>
  (List.range (min z 1+1)).all fun c =>
    let w : Window := ⟨k,x,y,z,a,b,c⟩
    if ∀ i, A.firstCountAt i w = 0 then true else decide (A.first w ≤ cache w)

theorem total_le_paid (A : TicketInputs) (t : Fin 28) (cache : Window → ℕ)
    (ok : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, A.paidTile (t.val+1) cache k x = true) :
    A.total t ≤ ({ A with first := cache } : TicketInputs).total t := by
  apply A.total_le_firstAmounts
  intro i
  apply prefix_le_on_paid
  intro w marked nz
  obtain ⟨⟨size, _, _, _, hx, hy, hz⟩, tx, ty, tz⟩ := marked
  change w.k+w.x+w.y+w.z ≤ t.val+1 at size
  have tile := ok w.k (by omega) w.x (by omega)
  simp only [paidTile, List.all_eq_true, List.mem_range] at tile
  have bound (r s : ℕ) (lo : r = 0 → s = 0) (hi : s < 2) : s < min r 1+1 := by
    by_cases h : r = 0
    · have := lo h
      omega
    · omega
  have test := tile w.y (by omega) w.z (by omega) w.tx (bound _ _ hx tx)
    w.ty (bound _ _ hy ty) w.tz (bound _ _ hz tz)
  have used : ¬ ∀ j, A.firstCountAt j w = 0 := fun h => nz (h i)
  change (if ∀ j, A.firstCountAt j w = 0 then true else decide (A.first w ≤ cache w)) = true at test
  rw [if_neg used] at test
  exact of_decide_eq_true test

#print axioms total_le_paid
end TicketInputs
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

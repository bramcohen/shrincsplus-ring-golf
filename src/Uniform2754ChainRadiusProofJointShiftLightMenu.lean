import Uniform2754ChainRadiusProofJointShiftSurface
import Uniform2754ChainRadiusProofJointShiftWideMenu
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000




open PhysicalSum.ChainRim
namespace WideFinal


set_option maxHeartbeats 4500000

theorem seats (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) (f : Flags)
    (hf : billFlag n d w E L f) :
    mass (upperProfile n d w E L f) (fun _ => 1) = n-w.k-E-L ∧
    mass (upperProfile n d w E L f) (fun c => c.2.2.2) = w.x := by
  obtain ⟨hl, hc⟩ := hf
  simp only [legalFlag] at hl
  obtain ⟨h1,h2,h3,h4,_⟩ := hl
  simp [LatePair.mass,ten,upperProfile,upperCold,LatePair.decode]
  <;> omega

def envelope (C R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool)
    (w : Window) (E L : ℕ) :=
  let b := n-w.k-E-L
  let H := fun t : Bool => if t then L else E
  ∑ s ∈ range (populationSize w.k H+1),
    upperLanes (surfaceFlags n d w E L) (upperProfile n d w E L) b w.x (fun p t a D j =>
      ∑ m ∈ Paired.Duty.selected d inc fst,
        let l := Partial.due inc d m
        weight C (Event.width i) w.k H n b (E+L) s l m *
          chosenFees R n d m l.card b s w.x p t a D j)

theorem envelopeBound (C R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool)
    (w : Window) (E L : ℕ) :
    tariff C R i n d inc fst w E L ≤ envelope C R i n d inc fst w E L := by
  unfold tariff
  refine Finset.sup_le fun f hf => ?_
  obtain ⟨eb,ea⟩ := seats n d w E L f (mem_filter.mp hf).2
  simp only [entry,price,envelope,eb,ea]
  have hh : f ∈ surfaceFlags n d w E L := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2⟩
  exact sum_le_sum fun s _ => ownerLanes _ (upperProfile n d w E L) _ _ _ _ hh

#print axioms envelopeBound
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

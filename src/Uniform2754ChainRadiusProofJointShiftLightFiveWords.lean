import Uniform2754ChainRadiusProofJointShiftLightDueWords
import Uniform2754ChainRadiusProofJointShiftLightFiveMenus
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
open Bands.Cohorts.ChainRim.Narrow.Carry (finalCeiling lastLayer)
open Bands.Cohorts.ChainRim.Adjusted.Tight
open PhysicalSum.ChainRim.PackedRow.MenuDP
set_option maxHeartbeats 7500000
set_option maxRecDepth 44000
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open Wide.History2754.Draws
open Wide.History2754.Draws
open Bands.Cohorts.ChainRim.Adjusted.Tight.FourPool




set_option Elab.async false
set_option maxHeartbeats 10000000

def packedF5 (d : Fin 4) (m : Mask) (c μ x : ℕ) :=
  let w := BatchMenu.DueWords.front μ x 5 d c m false
  w x 1 < BatchMenu.radix x ∧ ∀ j : Fin 4, j.val ≤ x →
    BatchMenu.pull w x 0 j.val ≤ upFront5 x j.val

def packedG5 (l : ℕ) (m : Mask) :=
  ∀ e : Fin 6,
    let w := BatchMenu.DueWords.back e.val 5 l m false
    w e.val 1 < BatchMenu.radix e.val ∧ ∀ a : Fin 4, ∀ j : Fin 6,
      a.val≤e.val → e.val≤3+a.val → j.val≤e.val →
      BatchMenu.pull w e.val a.val j.val ≤ upRear5 m.card a.val e.val j.val

def allF5 (d : Fin 4) (m : Mask) :=
  ∀ c μ x : Fin 2, packedF5 d m (2+c.val) (1+μ.val) (2+x.val)

theorem frontPacked5 (d : Fin 4) (m : Mask) (ok : allF5 d m) : FrontDue5 d m := by
  intro c μ x j hx hj
  have h := ok c μ ⟨x.val-2,by omega⟩
  dsimp only at h
  rw [show 2+(x.val-2)=x.val by omega] at h
  rw [BatchMenu.DueWords.frontRead (1+μ.val) 5 d (2+c.val) m false x.val j.val hj h.1]
  exact h.2 j hj

theorem rearPacked5 (l : ℕ) (m : Mask) (ok : packedG5 l m) (a : Fin 4) : RearDue5 l m a.val := by
  intro e j h0 h1 h2
  rw [BatchMenu.DueWords.backRead 5 l m false e.val a.val j.val h0 h2 (ok e).1]
  exact (ok e).2 a j h0 h1 h2
#print axioms frontPacked5
#print axioms rearPacked5
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

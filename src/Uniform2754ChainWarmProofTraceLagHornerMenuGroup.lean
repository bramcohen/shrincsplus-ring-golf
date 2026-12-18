import Uniform2754ChainWarmProofTraceLagHornerMenuSlots
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Sleep
open WarmCore.Intake (Occupancy)
open WarmCore.Intake.Light
open Send.Sleep
variable {i : Fin 28}

namespace Menus

private theorem selected {α : Type} {f : α → Prop} {hf : DecidablePred f} {s : Finset α} {b : α}
    (h : b ∈ @Finset.filter α f hf s) : f b := by
  letI := hf
  exact (mem_filter.mp h).2

def leftMatch (q : ℕ) (big : Bool) (d : Fin 4) (m : Mask) (t : Fin 4) (u : Mask) :=
  if 13 ≤ q ∧ big then u ∈ Bands.first t ∧ u.card = m.card else t=d ∧ u=m

def rightMatch (q s : ℕ) (big : Bool) (l : ℕ) (v : Mask) (n : ℕ) (w : Mask) :=
  if 13 ≤ q ∧ (big ∨ 4 ≤ s) then MenuDP.allowed q (n,w) ∧ lastKey (n,w) = lastKey (l%12,v)
  else n=l ∧ w=v

theorem frontBound (q k : ℕ) (d : Fin 4) (m : Mask) (big : Bool) (n j x : ℕ)
    (h : ∀ t u,leftMatch q big d m t u → initialRows q t k u big n 0 j ≤ x) :
    frontRow q d k m big n j ≤ x := by
  unfold frontRow
  dsimp only
  split
  · rename_i a
    unfold ceilingOn
    apply Finset.sup_le
    intro b hb
    exact h _ _ (by simpa only [leftMatch,if_pos a] using selected hb)
  rename_i a
  exact h _ _ (by simp [leftMatch,a])

theorem backBound (q l : ℕ) (v : Mask) (big : Bool) (s e j x : ℕ)
    (h : ∀ n w,rightMatch q s big l v n w → finalRows q n w big e s j ≤ x) :
    backRow q l v big s e j ≤ x := by
  unfold backRow
  dsimp only
  split
  · rename_i a
    unfold ceilingOn
    apply Finset.sup_le
    intro b hb
    exact h _ _ (by simpa only [rightMatch,if_pos a] using selected hb)
  rename_i a
  exact h _ _ (by simp [rightMatch,a])

#print axioms frontBound
#print axioms backBound

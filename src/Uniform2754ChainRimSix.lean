import Uniform2754ChainRimRough
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


open Polynomial




theorem saturated (n k c j : ℕ) (hc : 6 ≤ c) :
    Signed.mix (sleepers n k) (PhysicalSum.ChainRim.price c) j = pulse0 j := by
  have e : PhysicalSum.ChainRim.price c = pulse0 := by
    funext i
    simp [PhysicalSum.ChainRim.price,hc]
  rw [e,pulseMix]
  simp [pulse0,sleepers,unspentFee]

theorem kernelSix (q c s R N a D j : ℕ) (cs : List Assignment.Block) :
    kernelCost s R (q-c) (q-c-N+a) c cs D j =
      kernelCost s R (q-min 6 c) (q-min 6 c-N+a) (min 6 c) cs D j := by
  by_cases h : 6 ≤ c
  · rw [min_eq_left h]
    simp only [kernelCost,saturated _ _ _ _ h,saturated _ _ 6 _ le_rfl]
  rw [min_eq_right (by omega)]

theorem broadSix (q c s R N D j : ℕ) :
    broadCost s R (q-c) c N D j = broadCost s R (q-min 6 c) (min 6 c) N D j := by
  by_cases h : 6 ≤ c
  · rw [min_eq_left h]
    simp only [broadCost,saturated _ _ _ _ h,saturated _ _ 6 _ le_rfl]
  rw [min_eq_right (by omega)]

theorem roughSix (W : Library) (q : ℕ) (d : Fin 4) (count v n c : ℕ) (m w : Mask) :
    rough W q d count v n c m w = rough W q d count v n (min 6 c) m w := by
  unfold rough
  dsimp only
  iterate 5
    apply sum_congr rfl
    intro _ _
  rw [broadSix q c]

theorem wordSix (W : Library) (q : ℕ) (d : Fin 4) (x : Marked)
    (v p t c z j n u i : ℕ) (m w : Mask) :
    W.word q d x m v p t c z w j n u i = W.word q d x m v p t c 0 w (min 6 j) n u i := by
  unfold Library.word Library.cost together maskedCost
  dsimp only [terminal,Marked.step,Counts.advance]
  iterate 5
    apply sum_congr rfl
    intro _ _
  rw [kernelSix q j]

def compactLane (v : ℕ) (F : ℕ → ℚ) (j : ℕ) :=
  ∑ i ∈ (range (v+1)).filter (fun i => min 6 i=j),F i

theorem capSum (v : ℕ) (F G : ℕ → ℚ) (h : ∀ i,G i=G (min 6 i)) :
    (∑ i ∈ range (v+1),F i * G i) =
      ∑ j ∈ range (min 6 v+1),compactLane v F j * G j := by
  have ok : ∀ i ∈ range (v+1),min 6 i ∈ range (min 6 v+1) := by
    intro i hi
    simp only [mem_range] at *
    omega
  rw [←sum_fiberwise_of_maps_to ok]
  apply sum_congr rfl
  intro j _
  rw [compactLane,sum_mul]
  apply sum_congr rfl
  intro i hi
  exact congrArg (F i * ·) ((h i).trans (congrArg G (mem_filter.mp hi).2))


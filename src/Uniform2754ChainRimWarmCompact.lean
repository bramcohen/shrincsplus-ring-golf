import Uniform2754ChainRimWarmLibrary
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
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


open Polynomial ChainRim.PackedRow


open Bands.Cohorts.ChainRim (Sound)

theorem endBroad {x : Marked} {q p t c v z n u i j : ℕ}
    (h : Sound x q) (hr : Bands.Cohorts.ChainRim.Reach x q p t c) (hv : v ≤ x.base.lit+p)
    (late : Bands.Cohorts.ChainRim.Reach (x.step v p t c z) q n u i) (hj : j ≤ v+n)
    (d : Fin 4) (s D y c7 z7 c8 z8 : ℕ) :
    let b := Adjusted.terminal q d x (x.step v p t c z) p n j u i c7 z7 c8 z8
    kernelCost s b.ctx.extra b.ctx.dark b.ctx.recent b.ctx.active b.ctx.blocks D y ≤
      broadCost s (x.base.lit+p-v) (q-j) j (q-(x.base.lit+p+n)) D y := by
  dsimp only [Adjusted.terminal,Marked.step,Counts.advance]
  simp only [Sound,Bands.Cohorts.ChainRim.Reach,Counts.size,Marked.step,Counts.advance] at h hr late
  apply PackedRow.fiveBroad <;> first | omega | unfold oldBound; split <;> omega

theorem roughBound {x : Marked} {q p t c v z n u i j : ℕ}
    (h : Sound x q) (hr : Bands.Cohorts.ChainRim.Reach x q p t c) (hv : v ≤ x.base.lit+p)
    (late : Bands.Cohorts.ChainRim.Reach (x.step v p t c z) q n u i) (hj : j ≤ v+n)
    (d : Fin 4) (W : Library) (m w : Mask) (c7 z7 c8 z8 : ℕ) :
    joint W q d x m v p t c c7 z7 z w j n u i c8 z8 ≤ rough W q d (x.base.lit+p) v n j m w := by
  let cell := Adjusted.terminal q d x (x.step v p t c z) p n j u i c7 z7 c8 z8
  have hc : ∀ b ∈ cell.ctx.blocks,0 ≤ b.u := by
    intro b hb
    simp only [cell,Adjusted.terminal,five,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl <;> norm_num
  unfold joint menuCost together cost maskedCost rough
  dsimp only
  iterate 5
    apply sum_le_sum
    intro a ha
  refine mul_le_mul (le_abs_self _) ((bounds _ _ _ _ _ _ _ _ _ hc).2.trans (Temperature.endBroad h hr hv late hj d _ _ _ c7 z7 c8 z8)) ?_ (abs_nonneg _)
  exact (bounds _ _ _ _ _ _ _ _ _ hc).1

theorem wordSix (W : Library) (q : ℕ) (d : Fin 4) (x : Marked)
    (v p t c z j n u i : ℕ) (m w : Mask) (c7 z7 c8 z8 : ℕ) :
    joint W q d x m v p t c c7 z7 z w j n u i c8 z8 = joint W q d x m v p t c c7 z7 0 w (min 6 j) n u i c8 z8 := by
  unfold joint menuCost together cost maskedCost
  dsimp only [Adjusted.terminal,Marked.step,Counts.advance]
  iterate 5
    apply sum_congr rfl
    intro _ _
  rw [Temperature.kernelSix q j]


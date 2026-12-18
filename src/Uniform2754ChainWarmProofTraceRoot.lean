import Uniform2754ChainWarmProofTraceSeed
import Uniform2754ChainWarmProofRootClip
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

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

theorem rootHead (l q : ℕ) (r : ℚ) (g : ℕ → ℕ → ℕ → ℚ)
    (stop : ∀ n, 0 < n → n ≤ q-l → g n 0 0 = 0) :
    planned (initialMark l) (q-(initialMark l).base.size) r g = g 0 0 0 := by
  have dual (f : ℕ → ℕ → ℚ) : dualScan 0 0 f = f 0 0 := by
    simp [dualScan,scan,Cohorts.unit]
  simp only [initialMark,planned,dual,Nat.zero_add,Counts.size,Nat.add_zero]
  unfold scan
  rw [sum_eq_single 0]
  · simp [Cohorts.unit]
  · intro j hj nz
    rw [mem_range] at hj
    simp only [stop j (by omega) (by omega),mul_zero]
  intro h
  simp at h

def rootKey (s : Marked) : Key := ⟨s.base.lit,0,0,0,0,0,0⟩

theorem keyInitial {s : Marked} {q : ℕ} {K : PolicyRow} (h : s ∈ initialSet q K) :
    initialMark (rootKey s).live = s := by
  obtain ⟨l,_,rfl⟩ := mem_image.mp h
  rfl

theorem clipped (u unit q k : ℕ) (K : PolicyRow) (hq : q ≤ 28) (hk : 0 < k) :
    push u k q (lanes shelf unit u) K 6
      (rowMass (initialSet q K) (fun s => seedMass u q s.base.lit) (u^q)) =
    rank k q (lanes shelf unit u) K 6
      (keyMass ((initialSet q K).image rootKey) (fun b => seedMass u q b.live) (u^q)) := by
  funext f
  have inj : Set.InjOn rootKey (↑(initialSet q K)) := by
    intro a ha b hb e
    exact (keyInitial ha).symm.trans ((congrArg (fun i => initialMark i.live) e).trans (keyInitial hb))
  unfold push rank arrive rowMass keyMass
  rw [sum_image inj]
  apply sum_congr rfl
  intro s hs
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hs
  have hl' := mem_range.mp (mem_filter.mp hl).1
  try dsimp only
  rw [rootHead]
  · simp only [if_pos hk]
    rfl
  intro n hn fit
  split
  · apply sum_eq_zero
    intro j hj
    change j ∈ range (l+n+1) at hj
    rw [mem_range] at hj
    simp only [compress,initialMark,show index 6 = 0 by rfl]
    rw [Narrow.Root.noRootArrivals unit u l n 0 j ∅ false (by omega) hn (by omega) (by omega),
      Narrow.Root.noRootArrivals unit u l n 0 j ∅ true (by omega) hn (by omega) (by omega)]
    simp
  exact rfl

#print axioms clipped

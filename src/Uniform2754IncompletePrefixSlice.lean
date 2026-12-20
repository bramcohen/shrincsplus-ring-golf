import Uniform2754IncompletePrefixListed
import Uniform2754IncompletePrefixCohort
import Uniform2754IncompleteInjections
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem.Layout
local instance : DecidableEq FrameOf := Classical.decEq _
variable (j : Fin 44) (k : Fin 3) (x : Ticket) (f : FrameOf)

def sliceWeight (z : Stopped.Term k q j.val x) : ℚ :=
  if firstFrame k x j.val = f then z.weight else 0

theorem sliceNN (z : Stopped.Term k q j.val x) : 0 ≤ sliceWeight j k x f z := by
  unfold sliceWeight
  split
  · rw [Stopped.Term.weight_eq]
    exact probNN _
  exact le_rfl

theorem sliceBound (early : j.val < 34) (d : ↥(catalog j k L q)) (positive : 0 < q) :
    probability (fun b => population d (b,x)) ≤
      2 * (1/2:ℚ)^(plan d).pattern.bits *
        ∑ z ∈ Stopped.family k x positive j.isLt,
          sliceWeight j k x d.val.first z * ∏ a ∈ labels d, z.state.fee a := by
  by_cases eq : firstFrame k x j.val = d.val.first
  · rw [mul_sum]
    refine bucketUnion _ _ (fun z b => Uniform2754.HighSource.history z.box b ∧
      GapReceipt.Listed (firstFrame k x j.val) (Event.tapes k b) (j.val+1) 11 d.val.marks)
      _ (fun _ h => populationCover positive h) ?_
    intro z _
    have lim := Stopped.individualListed z early d.val.marks
    rw [bitsPrice] at lim
    rw [sliceWeight,if_pos eq]
    change _ ≤ 2 * (1/2:ℚ)^(extraBits d.val.marks) *
      (z.weight * ∏ a ∈ Uniform2754.HighSource.owners d.val.marks, z.state.fee a)
    exact lim.trans (le_of_eq (by ring))
  have none (b : Bucket q) : ¬ population d (b,x) := fun h => eq h.2.1
  simp [probability,avg,Masks.ind,none,sliceWeight,eq]

#print axioms sliceBound
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

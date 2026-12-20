import Uniform2754IncompletePrefixSlice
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
variable {ι : Type} {S : Finset ι} {f : ι → FrameOf}

theorem singleFrame (inj : Set.InjOn f (↑S : Set ι))
    (x : Ticket) (z : Stopped.Term k q j.val x) :
    ∑ u ∈ S, sliceWeight j k x (f u) z ≤ z.weight := by
  rcases Classical.em (∃ u ∈ S, firstFrame k x j.val = f u) with e|e
  · obtain ⟨u,hu,eq⟩ := e
    rw [sum_eq_single_of_mem u hu]
    · rw [sliceWeight,if_pos eq]
    intro v hv diff
    exact if_neg (fun h => diff (inj hv hu (h.symm.trans eq)))
  rw [sum_eq_zero (fun u hu => show sliceWeight j k x (f u) z = 0 from
    if_neg (fun h => e ⟨u,hu,h⟩)),Stopped.Term.weight_eq]
  exact probNN _

#print axioms singleFrame
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

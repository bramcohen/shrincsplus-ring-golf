import Uniform2754IncompleteWaveHandoff
import Uniform2754IncompleteWaveTransfer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
open _root_.Uniform2754.IncompleteSlots (slotsOf)

variable {k : Fin 3} {r : Ticket} {b : Bucket n} {B : ℕ} {u v : Stage n}

/-- The next early class includes its fresh ordinary and early repair labels.
Only the next late class can contain a returning owner. -/
def joinStages (a : modelsAt k r b univ B u.x) (d : modelsAt k r b univ (B+4) v.x)
    (W : Finset (Fin n)) (free : W ⊆ u.ownersᶜ)
    (old : earlier (Event.tapes k b) (Event.path k r) B (slotsOf u.M) W)
    (Y Z : Finset (Fin n))
    (early : ∀ i ∈ Y, firstFour (Event.path k (b i)) (Event.path k r) (B+4))
    (late : Disjoint (v.owners ∪ Y) Z) : Transfer n where
  O := u.owners
  I := v.centers
  W := W
  X := v.fresh ∪ Y
  Z := Z
  live := by
    rw [liveHandoff a d]
    exact filter_subset _ _
  sep := disjoint_left.mpr fun _ m h => mem_compl.mp (free h) m
  fresh := by
    have live : activeSet k (Event.path k r) b B u.owners :=
      fun i h => ((activeIff a i).mp h).2
    have lt : ∀ i ∈ slotsOf u.M, i < 4 := by
      intro i m
      simp [slotsOf] at m
      exact m.1
    exact disjoint_union_right.mpr
      ⟨nextDisjoint a d W old,earlyDisjoint live _ lt old Y early⟩
  unpaid := by
    rw [←v.split.1] at late
    exact late.mono_left (subset_union_left.trans subset_union_left)
  later := by
    rw [←v.split.1] at late
    exact late.mono_left (union_subset_union subset_union_right (Subset.refl _))

#print axioms joinStages
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

import ReaderMeasurePhysical2752
import ReaderMeasureSwap2752
import ReaderMeasureMask2752

/-! R4, CM and FF with one weight, one actual mask and one free set.
See ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf Alias29.Shortage Alias29.U2754.Images Finset
open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable strong)
open Uniform2752.Reuse.Mask (avgKeys nu)
open Uniform2752.Reuse.Mask.LogRows (Calls decisions failure Replacement)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 220000
set_option exponentiation.threshold 550
attribute [local irreducible] unpackCoefficients

variable {D : Finset Query} (hb : Bank.book ⊆ D) (C : Calls D)
    (coin : Draw) (tree : RawTable × Unit → coin.I → Block (D → Ans))
    {V : Type} (B : Book (start D coin tree) V) (n : ℕ)
    (c : Copies B.space)

def exteriorMask (e : B.space.Exterior n) : Failures :=
  decisions hb C (Root.key coin tree e.1).2.2

abbrev projected := source D coin tree B.extension n (c.perm n)

def LocalRows : Prop :=
  ∀ b : B.space.Leaf n, Replacement hb C (Root.key coin tree b.1.1).2.2
    ((projected coin tree B n c).key b).2.2

theorem common_mask (localRows : LocalRows hb C coin tree B n c) (b : B.space.Leaf n) :
    failure hb C ((projected coin tree B n c).key b) =
      exteriorMask hb C coin tree B n (B.space.exterior n b) :=
  (localRows b).mask_eq.symm

theorem common_usable (localRows : LocalRows hb C coin tree B n c) (b : B.space.Leaf n) :
    usable (failure hb C ((projected coin tree B n c).key b)) ↔
      usable (exteriorMask hb C coin tree B n (B.space.exterior n b)) := by
  rw [common_mask hb C coin tree B n c localRows b]

theorem joint (localRows : LocalRows hb C coin tree B n c) :
    (projected coin tree B n c).Represents (avgKeys nu (Experiment.original D)) ∧
    (∀ e j, (∑ b : B.space.Leaf n, if B.space.exterior n b = e ∧ B.space.column n b = j
      then B.space.wt n b else 0) = B.space.marginal n e / 2^256) ∧
    (∀ b : B.space.Leaf n, failure hb C ((projected coin tree B n c).key b) =
        exteriorMask hb C coin tree B n (B.space.exterior n b)) ∧
    (∀ (P : B.space.Fine → Prop) (N : Finset Query), (∀ i, P i → B.space.cells i = N) →
      ∀ (w : Words N) (d : Tape n),
        (∑ b : B.space.Leaf n, if P b.1 ∧ B.space.assignment n b = ⟨N,(w,d)⟩
          then B.space.wt n b else 0) =
        (∑ b : B.space.Leaf n, if P b.1 then B.space.wt n b else 0) /
          (2^256 : ℚ)^(N.card+n)) :=
  ⟨exchanged_rep D coin tree B.extension n c,B.space.cm n,
    common_mask hb C coin tree B n c localRows,B.space.ff n⟩

#print axioms common_mask
#print axioms common_usable
#print axioms joint
end
end Uniform2752.Reader.Prep.Measure

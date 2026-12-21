import Uniform2754IncompleteD1SplitUnits

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide.Thinning
set_option Elab.async false

def splitTargets (r : Row) (t : ℕ) (s : ℕ → State) (q : ℕ) (split : Marks) :=
  (range (q+1)).biUnion fun k =>
    ((strictMoves r t (s k)).map (target r t (s k) (heldMarks (s k) split))).toFinset

def splitWeight (r : Row) (t : ℕ) (s : State) (split : Marks) :=
  unitSum r t s (heldMarks s split) (strictMoves r t s)

theorem splitProduct (r : Row) (t q : ℕ) (s : ℕ → State) (m : ℕ → ℕ) (split : Marks)
    (size : ∀ k ≤ q, m k ≠ 0 → k + split.active.length ≤ (s k).center)
    (hi : ∀ k ≤ q, m k ≠ 0 → (s k).center ≤ 28) (f : State → ℚ) :
    ∑ k ∈ range (q+1), (m k : ℚ) * binomial k (afterThin rankPrice r t f (s k) split) =
      (∑ y ∈ splitTargets r t s q split, ∑ j ∈ range (q+1),
        (strictThin q (fun k => m k * splitWeight r t (s k) split y) j : ℚ) *
          (1 / 2^176 * f (addState (j + split.active.length) y))) +
      ∑ k ∈ range (q+1), (m k : ℚ) * afterThin rankPrice r t f (s k) split k := by
  refine splitChannels (splitTargets r t s q split) r t q s m split size
    (fun y k => splitWeight r t (s k) split y) (fun _ => 1 / 2^176) id ?_ f
  intro k hk nz pos g
  have lim := size k hk nz
  apply splitByDestination split (by omega) (hi k hk nz)
  intro v hv
  exact mem_biUnion.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le hk),
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩)⟩

#print axioms splitProduct
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

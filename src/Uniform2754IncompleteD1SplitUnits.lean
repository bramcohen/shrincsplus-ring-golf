import Uniform2754IncompleteD1SplitChannels
import Uniform2754IncompleteD1MoveUnits

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def heldMarks (s : State) (m : Marks) :=
  {m with retired := m.retired ++ s.marks.retired}

def unitSum (r : Row) (t : ℕ) (s : State) (m : Marks) (l : List Move) (y : State) :=
  (l.map fun v => if target r t s m v = y then moveUnits rankPrice r t s m v else 0).sum

theorem unitByDestination (r : Row) (t : ℕ) (s : State) (m : Marks) (l : List Move)
    (cap : ∀ v ∈ l, v.shift ≤ 128) (H : Finset State)
    (cover : ∀ v ∈ l, target r t s m v ∈ H) (f : State → ℚ) :
    (l.map (reward rankPrice r t f s m)).sum =
      ∑ y ∈ H, (unitSum r t s m l y : ℚ) * ((1 / 2^176) * f y) := by
  unfold unitSum
  induction l with
  | nil => simp
  | cons v vs ih =>
    have mem : v ∈ v::vs := by simp
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_mul,sum_add_distrib]
    rw [ih (fun w hw => cap w (List.mem_cons_of_mem _ hw))
      (fun w hw => cover w (List.mem_cons_of_mem _ hw))]
    congr 1
    rw [sum_eq_single_of_mem _ (cover v mem)]
    · rw [if_pos rfl,reward,moveUnitsEq _ _ _ _ _ _ (cap v mem)]
      ring
    · intro y _ ne
      simp only [if_neg (Ne.symm ne),Nat.cast_zero,zero_mul]

theorem splitByDestination {r : Row} {t : ℕ} {s : State} (m : Marks)
    (pos : 0 < s.center) (hi : s.center ≤ 28) (H : Finset State)
    (cover : ∀ v ∈ strictMoves r t s, target r t s (heldMarks s m) v ∈ H) (f : State → ℚ) :
    splitBase r t f s m =
      ∑ y ∈ H, (unitSum r t s (heldMarks s m) (strictMoves r t s) y : ℚ) *
        ((1 / 2^176) * f y) := by
  apply unitByDestination r t s (heldMarks s m) (strictMoves r t s) _ H cover f
  intro v hv
  have h := shiftCap pos hv
  omega

#print axioms splitByDestination
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

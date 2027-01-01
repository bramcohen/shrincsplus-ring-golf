import HT3LaunchLazyAgain2752

/-! Subtrees of the one-based HT3 heap. A call on one child
leaves its parent and the entire opposite subtree outside. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Frames (capacity)
variable {m : Mode} {h : Hash} {s u t z : MachineState} {seed : BitVec 128} {ra sp : Word}
  {a : Draw} {c d e : Nat → Nat} {i j k n b x y p q : Nat}

inductive Under (j : Nat) : Nat → Prop
  | here : Under j j
  | step {i : Nat} : j < i → Under j (i/2) → Under j i

theorem Under.le (w : Under j i) : j ≤ i := by cases w <;> omega

theorem Under.gap (w : Under j i) : j = i ∨ 2*j ≤ i := by
  cases w with
  | here => exact .inl rfl
  | step _ prev => have := prev.le; omega

theorem Under.left (pos : 0 < j) : Under j (2*j) :=
  .step (by omega) (by rw [show 2*j/2 = j by omega]; exact .here)

theorem Under.right (pos : 0 < j) : Under j (2*j+1) :=
  .step (by omega) (by rw [show (2*j+1)/2 = j by omega]; exact .here)

theorem Under.trans (a : Under j k) (b : Under k i) : Under j i := by
  induction b with
  | here => exact a
  | step hi _ ih => exact .step (lt_of_le_of_lt a.le hi) ih

theorem Under.chain (a : Under j i) (b : Under k i) (le : j ≤ k) : Under j k := by
  induction a with
  | here => rw [le_antisymm le b.le]; exact .here
  | step hi prev ih =>
    cases b with
    | here => exact .step hi prev
    | step _ step => exact ih step

theorem Under.parts (a : Under j i) : i = j ∨ Under (2*j) i ∨ Under (2*j+1) i := by
  induction a with
  | here => exact .inl rfl
  | @step i _ _ ih =>
    right
    rcases ih with eq|l|r
    · rcases show i = 2*j ∨ i = 2*j+1 by omega with rfl|rfl
      · exact .inl .here
      exact .inr .here
    · have := l.le
      exact .inl (.step (by omega) l)
    have := r.le
    exact .inr (.step (by omega) r)

theorem Under.disjoint (pos : 0 < j) (l : Under (2*j) i) (r : Under (2*j+1) i) : False := by
  have := (l.chain r (by omega)).gap
  omega

theorem Draw.parts (a : Draw) :
    (a.child = 2*a.j ∧ a.sibling = 2*a.j+1) ∨
    (a.child = 2*a.j+1 ∧ a.sibling = 2*a.j) := by
  cases side : a.right <;> simp [Draw.child,Draw.sibling,side]

theorem Draw.below (a : Draw) (pos : 0 < a.j) :
    Under a.j a.child ∧ Under a.j a.sibling := by
  rcases a.parts with ⟨left,right⟩|⟨right,left⟩
  · rw [left,right]; exact ⟨.left pos,.right pos⟩
  rw [left,right]; exact ⟨.right pos,.left pos⟩

theorem Draw.disjoint (a : Draw) (pos : 0 < a.j) (sib : Under a.sibling i) :
    ¬ Under a.child i := by
  intro ch
  rcases a.parts with ⟨left,right⟩|⟨right,left⟩
  · rw [left] at ch
    rw [right] at sib
    exact Under.disjoint pos ch sib
  rw [left] at sib
  rw [right] at ch
  exact Under.disjoint pos sib ch

#print axioms Under.le
#print axioms Under.gap
#print axioms Under.left
#print axioms Under.right
#print axioms Under.trans
#print axioms Under.chain
#print axioms Under.parts
#print axioms Under.disjoint
#print axioms Draw.parts
#print axioms Draw.below
#print axioms Draw.disjoint
end Alias29.U2752.HT3.Launch.Group.Lazy

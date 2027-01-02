import HT3LaunchLazyRowState2752

/-! Maintain each descendant row independently of the active frame.
A caller can save the left and right sides across a parent scan. -/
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

def Forest (u : MachineState) (c : Nat → Nat) (j : Nat) :=
  ∀ i, Under j i → i < 412 → RowState u c i

def Children (u : MachineState) (c : Nat → Nat) (j : Nat) :=
  Forest u c (2*j) ∧ Forest u c (2*j+1)

theorem Forest.atRoot (f : Forest u c j) (hi : j < 412) : RowState u c j :=
  f _ .here hi

theorem Forest.part (f : Forest u c j) (h : Under j i) : Forest u c i :=
  fun k sub => f k (h.trans sub)

theorem Forest.children (f : Forest u c j) (pos : 0 < j) : Children u c j :=
  ⟨f.part (.left pos),f.part (.right pos)⟩

theorem Children.join (b : Children u c j) (row : RowState u c j) : Forest u c j := by
  intro i sub hi
  rcases sub.parts with rfl|l|r
  · exact row
  · exact b.1 i l hi
  exact b.2 i r hi

theorem Children.sides (b : Children u c a.j) :
    Forest u c a.child ∧ Forest u c a.sibling := by
  rcases a.parts with ⟨l,r⟩|⟨r,l⟩
  · rw [l,r]; exact b
  rw [l,r]; exact And.symm b

theorem Children.assemble (l : Forest u c a.child) (r : Forest u c a.sibling) :
    Children u c a.j := by
  rcases a.parts with ⟨left,right⟩|⟨right,left⟩
  · rw [left] at l; rw [right] at r; exact ⟨l,r⟩
  rw [left] at r; rw [right] at l; exact ⟨r,l⟩

theorem Forest.move (f : Forest u c j)
    (work : ∀ i, Under j i → i < 824 → Work m h s u z c d i n b) : Forest z d j := by
  intro i sub hi
  by_cases pos : 0 < i
  · exact (f i sub hi).move ⟨work i sub (by omega),
      (work (2*i) (sub.trans (.left pos)) (by omega)).length,
      (work (2*i+1) (sub.trans (.right pos)) (by omega)).length⟩
  have zero : i = 0 := by omega
  subst i
  intro room
  have : capacity 0 = 0 := rfl
  omega

theorem Children.move (b : Children u c j) (pos : 0 < j)
    (work : ∀ i, j < i → i < 824 → Work m h s u z c d i n x) : Children z d j := by
  exact ⟨b.1.move (fun i sub => work i (by have := sub.le; omega)),
    b.2.move (fun i sub => work i (by have := sub.le; omega))⟩

theorem Forest.bottom (p : RowState u c j) (lo : 206 ≤ j) : Forest u c j := by
  intro i sub top
  rcases sub.gap with rfl|hi
  · exact p
  omega

#print axioms Forest.atRoot
#print axioms Forest.part
#print axioms Forest.children
#print axioms Children.join
#print axioms Children.sides
#print axioms Children.assemble
#print axioms Forest.move
#print axioms Children.move
#print axioms Forest.bottom
end Alias29.U2752.HT3.Launch.Group.Lazy

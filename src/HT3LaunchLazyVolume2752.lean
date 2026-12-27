import HT3LaunchLazyForest2752

/-! Sum a quantity over one subtree. With current list lengths this
counts exactly the HASH blocks stored in those lists. -/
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

def volume (c : Nat → Nat) (j : Nat) : Nat :=
  if 2 ≤ j ∧ j < 412 then c j + volume c (2*j) + volume c (2*j+1) else c j
termination_by 412-j
decreasing_by all_goals omega

theorem volume_node (c : Nat → Nat) (lo : 2 ≤ j) (hi : j < 412) :
    volume c j = c j + volume c (2*j) + volume c (2*j+1) := by
  rw [volume,if_pos ⟨lo,hi⟩]

theorem volume_tip (c : Nat → Nat) (lo : 412 ≤ j) : volume c j = c j := by
  rw [volume,if_neg (by omega)]

theorem volume_draw (c : Nat → Nat) (lo : 2 ≤ a.j) (hi : a.j < 412) :
    volume c a.j = c a.j + volume c a.child + volume c a.sibling := by
  rw [volume_node c lo hi]
  rcases a.parts with ⟨l,r⟩|⟨r,l⟩
  · rw [l,r]
  rw [l,r]; omega

theorem volume_mono {j : Nat} (lo : 2 ≤ j) (hi : j < 824)
    (le : ∀ i, Under j i → i < 824 → c i ≤ d i) : volume c j ≤ volume d j := by
  by_cases top : j < 412
  · rw [volume_node c lo top,volume_node d lo top]
    apply Nat.add_le_add
    · apply Nat.add_le_add (le j .here hi)
      exact volume_mono (by omega) (by omega)
        (fun i sub => le i ((Under.left (by omega)).trans sub))
    exact volume_mono (by omega) (by omega)
      (fun i sub => le i ((Under.right (by omega)).trans sub))
  rw [volume_tip c (show 412 ≤ j by omega),volume_tip d (show 412 ≤ j by omega)]
  exact le j .here hi
termination_by 412-j
decreasing_by all_goals omega

theorem volume_same (lo : 2 ≤ j) (hi : j < 824)
    (eq : ∀ i, Under j i → i < 824 → d i = c i) : volume d j = volume c j :=
  le_antisymm (volume_mono lo hi (fun i sub top => (eq i sub top).le))
    (volume_mono lo hi (fun i sub top => (eq i sub top).ge))

theorem Inventory.volume_le (inv : Inventory s u c) (lo : 2 ≤ j) (hi : j < 824) :
    volume c j ≤ volume capacity j :=
  volume_mono lo hi (fun i sub top => (inv.lists i (lo.trans sub.le) top).bound)

theorem volume_bump (w c : Nat → Nat) (lo : 2 ≤ j) (hi : j < 412) (b : Nat) :
    volume (fun i => w i * bump c j b i) j =
      volume (fun i => w i * c i) j + w j * b := by
  have same (k : Nat) (gt : j < k) (top : k < 824) :
      volume (fun i => w i * bump c j b i) k = volume (fun i => w i * c i) k := by
    apply volume_same (by omega) top
    intro i sub _
    have h := sub.le
    rw [bump,if_neg (show i ≠ j by omega),Nat.add_zero]
  rw [volume_node _ lo hi,volume_node (fun i => w i * c i) lo hi,
    same (2*j) (by omega) (by omega),same (2*j+1) (by omega) (by omega),
    bump,if_pos rfl,Nat.mul_add]
  omega

theorem volume_inc (c : Nat → Nat) (lo : 2 ≤ j) (hi : j < 412) (b : Nat) :
    volume (bump c j b) j = volume c j + b := by
  simpa only [Nat.one_mul] using volume_bump (fun _ => 1) c lo hi b

#print axioms volume_node
#print axioms volume_tip
#print axioms volume_draw
#print axioms volume_mono
#print axioms volume_same
#print axioms Inventory.volume_le
#print axioms volume_bump
#print axioms volume_inc
end Alias29.U2752.HT3.Launch.Group.Lazy

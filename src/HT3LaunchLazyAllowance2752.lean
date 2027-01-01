import HT3LaunchLazyVolume2752

/-! Weight each installed slot by the instructions charged to a
successful append. The charge for a blocked descent is separate. -/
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

/-- A child output pays for the descent and the parent's possible
scan to the end. A parent output pays for its own insertion and any
initial saved suffix. A blocked run can leave one unfinished descent
per level. -/
def returnCost (j : Nat) := 39 + 4*capacity j
def resumeCost (j : Nat) := 30 + 4*capacity (2*j)
def insertCost (j : Nat) := 48 + 7*capacity j

def rate (j : Nat) :=
  if j < 206 then resumeCost j + insertCost j + returnCost j
  else if j < 412 then 185 + returnCost j else 160

def bill (c : Nat → Nat) (j : Nat) := volume (fun i => rate i * c i) j

def stopCost (j : Nat) : Nat :=
  if 2 ≤ j ∧ j < 206 then resumeCost j + 18 + max (stopCost (2*j)) (stopCost (2*j+1))
  else 68
termination_by 206-j
decreasing_by all_goals omega

theorem stop_child (lo : 2 ≤ a.j) (hi : a.j < 206) :
    resumeCost a.j + 18 + stopCost a.child ≤ stopCost a.j := by
  conv => rhs; rw [stopCost,if_pos ⟨lo,hi⟩]
  apply Nat.add_le_add_left
  rcases a.parts with ⟨left,_⟩|⟨right,_⟩
  · rw [left]; exact le_max_left _ _
  rw [right]; exact le_max_right _ _

theorem stop_min (lo : 2 ≤ j) (hi : j < 206) : 4 ≤ stopCost j := by
  rw [stopCost,if_pos ⟨lo,hi⟩]
  omega

theorem same_cap (lo : 2 ≤ j) (hi : j < 412) : capacity (2*j+1) = capacity (2*j) := by
  obtain ⟨_,_,l,r⟩ := Uniform2752.Top.schedule ⟨j-1,by omega⟩
  rw [capacity,if_neg (by omega),capacity,if_neg (by omega)]
  change Uniform2752.Top.cap (2*(j-1+1)) = _ at l
  change Uniform2752.Top.cap (2*(j-1+1)+1) = _ at r
  have eq := r.trans l.symm
  rw [Nat.sub_add_cancel (by omega)] at eq
  exact eq

theorem Draw.cap (a : Draw) (lo : 2 ≤ a.j) (hi : a.j < 412) :
    capacity a.child = capacity (2*a.j) ∧ capacity a.sibling = capacity (2*a.j) := by
  rcases a.parts with ⟨l,r⟩|⟨r,l⟩ <;> rw [l,r,same_cap lo hi] <;> exact ⟨rfl,rfl⟩

theorem bill_node (c : Nat → Nat) (lo : 2 ≤ j) (hi : j < 412) :
    bill c j = rate j * c j + bill c (2*j) + bill c (2*j+1) := volume_node _ lo hi

theorem bill_draw (c : Nat → Nat) (lo : 2 ≤ a.j) (hi : a.j < 412) :
    bill c a.j = rate a.j * c a.j + bill c a.child + bill c a.sibling := volume_draw _ lo hi

theorem bill_same (lo : 2 ≤ j) (hi : j < 824)
    (eq : ∀ i, Under j i → i < 824 → d i = c i) : bill d j = bill c j :=
  volume_same lo hi (fun i sub top => by rw [eq i sub top])

theorem Inventory.bill_le (inv : Inventory s u c) (lo : 2 ≤ j) (hi : j < 824) :
    bill c j ≤ bill capacity j :=
  volume_mono lo hi (fun i sub top =>
    Nat.mul_le_mul_left _ (inv.lists i (lo.trans sub.le) top).bound)

#print axioms stop_child
#print axioms stop_min
#print axioms same_cap
#print axioms Draw.cap
#print axioms bill_node
#print axioms bill_draw
#print axioms bill_same
#print axioms Inventory.bill_le
end Alias29.U2752.HT3.Launch.Group.Lazy

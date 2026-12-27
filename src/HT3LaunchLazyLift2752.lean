import HT3LaunchLazyBase2752

/-! Lift a trace from the selected child to its parent. The parent
and the opposite subtree are unchanged for the whole child call. -/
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

theorem Path.lift (f : Path m h s u t c d a.child n b)
    (lo : 2 ≤ a.j) (hi : a.j < 412) :
    Path m h s u t c d a.j n b ∧
    bill d a.j + bill c a.child = bill c a.j + bill d a.child ∧
    d a.j = c a.j ∧ d a.sibling = c a.sibling := by
  have pos : 0 < a.j := by omega
  have lt : a.j < a.child := by unfold Draw.child; split <;> omega
  have gt : a.j < a.sibling := by unfold Draw.sibling; split <;> omega
  have top : a.sibling < 824 := by unfold Draw.sibling; split <;> omega
  have par := (f.work a.j (by omega) (by intro sub; have := sub.le; omega)).length
  have same (i : Nat) (sib : Under a.sibling i) (hi : i < 824) : d i = c i :=
    (f.work i hi (a.disjoint pos sib)).length
  refine ⟨⟨fun i top out => f.work i top (fun sub => out ((a.below pos).1.trans sub)),?_⟩,
    ?_,par,same _ .here top⟩
  · rw [volume_draw d lo hi,volume_draw c lo hi,par,f.added,
      volume_same (by omega) top same]
    omega
  rw [bill_draw d lo hi,bill_draw c lo hi,par,bill_same (by omega) top same]
  omega

theorem Demand.range (p : Demand u c a) (inv : Inventory s u c) :
    a.remaining ≤ capacity (2*a.j) ∧ a.remaining ≤ capacity a.child := by
  obtain ⟨_,_,lo,hi⟩ := p.children
  have bound := p.partners.trans (inv.lists a.sibling lo hi).bound
  obtain ⟨l,r⟩ := a.cap p.lo p.hi
  rw [r] at bound
  rw [l,Draw.remaining]
  omega

def openChildren (c : Nat → Nat) (j : Nat) :=
  capacity (2*j) + capacity (2*j+1) - (c (2*j) + c (2*j+1))

theorem Balanced.progress (f : Balanced d a) (ask : Asking m u c a) (inv : Inventory s t d) :
    openChildren d a.j < openChildren c a.j := by
  have lo := ask.lo
  have hi := ask.hi
  have l := (inv.lists (2*a.j) (by omega) (by omega)).bound
  have r := (inv.lists (2*a.j+1) (by omega) (by omega)).bound
  have drawn := f.child
  have other := f.sibling
  have old := ask.child
  have peer := ask.sibling
  unfold openChildren
  rcases a.parts with ⟨left,right⟩|⟨left,right⟩ <;>
    rw [left] at drawn old <;> rw [right] at other peer <;> omega

/-- Entry into the parent scan, from a saved CUR or a completed child.
q reserves the parent's initial cursor allowance on a fresh descent. -/
structure Pending (m : Mode) (h : Hash) (s u t : MachineState) (c d : Nat → Nat)
    (a : Draw) (n b k q : Nat) : Prop extends Path m h s u t c d a.j n b where
  same : d a.j = c a.j
  ready : Arrival m t d a k
  counts : Balanced d a
  children : Children t d a.j
  budget : bill c a.j + n + k + (4*a.remaining+5) + q ≤ bill d a.j + resumeCost a.j

theorem Arrival.pending (f : Arrival m u c a 25) (balanced : Balanced c a)
    (children : Children u c a.j) (inv : Inventory s u c) (h : Hash) :
    Pending m h s u u c c a 0 0 25 0 := by
  have len := (f.toDemand.range inv).1
  exact ⟨Path.ordinary inv (.refl _) ⟨fun _ _ => rfl,rfl⟩,rfl,f,balanced,children,
    by unfold resumeCost; omega⟩

#print axioms Path.lift
#print axioms Demand.range
#print axioms Balanced.progress
#print axioms Arrival.pending
end Alias29.U2752.HT3.Launch.Group.Lazy

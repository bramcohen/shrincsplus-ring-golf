import HT3LaunchLazyPick2752

/-! One bottom-level visit through the tip and partner scan. A miss
uses one free tip slot, and a hit additionally inserts the parent's pair. -/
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
  {a : Draw} {c : Nat → Nat} {i x y b : Nat}

/-- Frames whose pending work this bottom join leaves intact. -/
def Outside (a : Draw) (i : Nat) := i < 824 ∧ i ≠ a.j ∧ i ≠ a.child ∧ i ≠ a.sibling

theorem Outside.flip (o : Outside a i) : Outside a.otherSide i := by
  refine ⟨o.1,o.2.1,?_,?_⟩
  · rw [a.turn.1]; exact o.2.2.2
  · rw [a.turn.2.1]; exact o.2.2.1

theorem Asking.root (p : Asking m u c a) : Outside a 1 := by
  have lo := p.lo
  obtain ⟨left,_,right,_⟩ := p.nodes
  exact ⟨by decide,by omega,by omega,by omega⟩

def post (c : Nat → Nat) (a : Draw) (b : Nat) := bump (bump c a.child 1) a.j b

structure Visit (m : Mode) (h : Hash) (s u t z : MachineState) (c : Nat → Nat) (a : Draw)
    (x y b : Nat) : Prop where
  picked : Picked m h s u t c a x
  search : Round m h s t z (bump c a.child 1) a 16 y b
  work : ∀ i, Outside a i → Work m h s u z c (post c a b) i (x+y) (1+b)
  fuel : free (bump c a.child 1) a.otherSide + 1 = free c a
  cost : x+y ≤ 160 + 139*b
  result :
    (b = 0 ∧ Exhausted m t z a ∧ Asking m z (bump c a.child 1) a.otherSide) ∨
    (b = 1 ∧ ∃ i, i < a.remaining ∧ a.missed t i ∧ a.equal t i ∧
      Suspended m s z (post c a b) (a.next i))

theorem Picked.visit (p : Picked m h s u t c a x) (ask : Asking m u c a)
    (bottom : 206 ≤ a.j) (inv : Inventory s u c) (r : Loaded m h seed ra sp s) :
    ∃ z y b, Visit m h s u t z c a x y b := by
  obtain ⟨lt,_,_,_,ne⟩ := ask.nodes
  obtain ⟨_,_,_,sib,len,cap⟩ := ask.tips bottom inv
  have parent := p.work a.j (by omega) (ne_of_lt lt)
  have room := parent.length.symm ▸ ask.room
  have d := p.arrival
  have entry := d.entry parent.inventory r room
  obtain ⟨z,y,b,res⟩ := entry.run (d.layout parent.inventory) r parent.inventory.live saved_link
    (parent.inventory.output d.lo d.hi room)
  have out : Round m h s t z (bump c a.child 1) a 16 y b := res
  refine ⟨z,y,b,p,out,?_,?_,?_,?_⟩
  · intro i safe
    exact (p.work i safe.1 safe.2.2.1).trans
      (out.work d.toDemand parent.inventory room safe.1 safe.2.1)
  · have child := p.room
    rw [free,a.turn.1,a.turn.2.1,bump,if_neg ne.symm,bump,if_pos rfl,free]
    omega
  · have slow := p.price
    obtain ⟨one,cost⟩ := out.bound
    rw [parent.length] at cost
    have old := ask.room
    have split : b = 0 ∨ b = 1 := by omega
    rcases split with rfl | rfl <;> simp only [Nat.mul_zero,Nat.mul_one] at cost ⊢ <;> omega
  · rcases out.result with ⟨eq,_,miss,_⟩|⟨eq,_⟩
    · exact .inl ⟨eq,miss,ask.advance miss⟩
    subst b
    obtain ⟨i,hi,prev,hit,_,suspended,_⟩ := out.suspend d.toDemand parent.inventory room
    exact .inr ⟨rfl,i,hi,prev,hit,suspended⟩

#print axioms Outside.flip
#print axioms Asking.root
#print axioms Picked.visit
end Alias29.U2752.HT3.Launch.Group.Lazy

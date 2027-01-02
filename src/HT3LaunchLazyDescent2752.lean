import HT3LaunchLazyLift2752

/-! A clear cursor executes the selected child. A child success
supplies the parent's scan and preserves the opposite subtree. -/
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

theorem Asking.childRun (ask : Asking m u c a) (hi : a.j < 206)
    (inv : Inventory s u c) (children : Children u c a.j)
    (r : Loaded m h seed ra sp s) (solver : Solver m h s a.child) :
    (∃ z d n b, Outcome m h s u z c d a.j n b 0 (resumeCost a.j)) ∨
    ∃ t d n b, Pending m h s u t c d a n b 16 (resumeCost a.j) ∧
      openChildren d a.j < openChildren c a.j := by
  have lo := ask.lo
  have pos : 0 < a.j := by omega
  obtain ⟨lt,_,_,top,_⟩ := ask.nodes
  obtain ⟨v,down,kept,pc,frame,mode,next⟩ := ask.down inv r
  obtain ⟨left,right⟩ := children.sides (a := a)
  have live := left.move (m := m) (h := h) (n := 18) (b := 0) (s := s) (z := v) (d := c)
    (fun _ _ _ => Work.ordinary inv down kept)
  obtain ⟨t,d,n,b,p,out⟩ := solver ⟨pc,frame,mode⟩ next live
  have segment : Path m h s u t c d a.child (18+n) b := by
    simpa only [Nat.zero_add] using (Path.ordinary inv down kept).trans out.toPath
  obtain ⟨path,price,par,sib⟩ := segment.lift lo ask.hi
  have cost := out.cost
  have len := out.length
  rcases out.result with ⟨rfl,i,inside,top,full,here,whereAt⟩|⟨rfl,sub,row,idx,park⟩
  · have budget := stop_child (a := a) lo hi
    refine .inl ⟨t,d,_,_,path,par,?_,.inl ⟨rfl,i,
      (a.below pos).1.trans inside,top,full,here,whereAt⟩⟩
    simp at cost ⊢
    omega
  have back := segment.work a.j (by omega) (by intro prev; have := prev.le; omega)
  have arrival := ask.returned back park.pc (by rw [park.frame,idx]) park.mode (by omega)
  have counts : Balanced d a := ⟨by rw [len,ask.child],sib.trans ask.sibling⟩
  have peer : Forest t d a.sibling :=
    right.move (fun i under high => segment.work i high (a.disjoint pos under))
  refine .inr ⟨t,d,_,_,⟨path,par,arrival,counts,Children.assemble sub peer,?_⟩,
    counts.progress ask back.inventory⟩
  have bound := (arrival.toDemand.range back.inventory).2
  simp [returnCost] at cost
  omega

#print axioms Asking.childRun
end Alias29.U2752.HT3.Launch.Group.Lazy

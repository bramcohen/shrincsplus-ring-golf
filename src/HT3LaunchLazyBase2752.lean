import HT3LaunchLazyPath2752

/-! Use the checked bottom loop as the base case of the general
subtree rule, preserving its exact tip and pair counts. -/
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

theorem bottom_mass (c : Nat → Nat) (lo : 206 ≤ j) (hi : j < 412) :
    volume c j = c j + c (2*j) + c (2*j+1) := by
  rw [volume_node c (by omega) hi,volume_tip c (show 412 ≤ 2*j by omega),
    volume_tip c (show 412 ≤ 2*j+1 by omega)]

theorem bottom_bill (c : Nat → Nat) (lo : 206 ≤ j) (hi : j < 412) :
    bill c j = (185+returnCost j)*c j + 160*c (2*j) + 160*c (2*j+1) := by
  rw [bill,bottom_mass _ lo hi]
  simp only [rate,if_neg (show ¬ j < 206 by omega),if_pos hi,
    if_neg (show ¬ 2*j < 206 by omega),if_neg (show ¬ 2*j < 412 by omega),
    if_neg (show ¬ 2*j+1 < 206 by omega),if_neg (show ¬ 2*j+1 < 412 by omega)]

theorem Inventory.tip_pair (inv : Inventory s u c) (lo : 206 ≤ j) (hi : j < 412) :
    c (2*j) + c (2*j+1) ≤ 10 := by
  have left := (inv.lists (2*j) (by omega) (by omega)).bound
  have right := (inv.lists (2*j+1) (by omega) (by omega)).bound
  rw [tip_size (by omega)] at left right
  omega

theorem Service.outcome (f : Service m h s u z c d j n b p) (inv : Inventory s u c) :
    Outcome m h s u z c d j n (b+p) p 0 := by
  have lo := f.lo
  have hi := f.hi
  have pos : 0 < j := by omega
  have old := inv.tip_pair lo hi
  have new := f.bound.2.1.tip_pair lo hi
  have fuel := f.fuel
  unfold vacancies at fuel
  have len := f.length
  have price := f.price
  refine ⟨⟨?_,?_⟩,len,?_,?_⟩
  · intro i top outside
    exact f.work _ ⟨top,by rintro rfl; exact outside .here,
      by rintro rfl; exact outside (.left pos),by rintro rfl; exact outside (.right pos)⟩
  · rw [bottom_mass d lo hi,bottom_mass c lo hi]; omega
  · rw [bottom_bill c lo hi,bottom_bill d lo hi,len,Nat.mul_add _ (c j),
      stopCost,if_neg (show ¬ (2 ≤ j ∧ j < 206) by omega)]
    rcases f.result with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp <;> omega
  rcases f.result with ⟨rfl,pc,⟨frame,full⟩|⟨frame,left,_⟩⟩|⟨rfl,row,rfl,park⟩
  · exact .inl ⟨rfl,j,.here,by omega,full,pc,frame⟩
  · exact .inl ⟨rfl,2*j,.left pos,by omega,left.trans (tip_size (by omega)).symm,pc,frame⟩
  exact .inr ⟨rfl,Forest.bottom park.rest lo,row,rfl,park⟩

theorem Solver.bottom (lo : 206 ≤ j) (hi : j < 412) (r : Loaded m h seed ra sp s) :
    Solver m h s j := by
  intro u c atPC inv forest
  have q : Request m u c j :=
    ⟨lo,hi,atPC.pc,atPC.frame,(forest.atRoot hi).wake (by omega) hi atPC⟩
  obtain ⟨z,d,n,draws,p,f⟩ := q.serve inv r
  exact ⟨z,d,n,_,p,f.outcome inv⟩

#print axioms bottom_mass
#print axioms bottom_bill
#print axioms Inventory.tip_pair
#print axioms Service.outcome
#print axioms Solver.bottom
end Alias29.U2752.HT3.Launch.Group.Lazy

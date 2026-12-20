import Uniform2754IncompleteWaveArrival
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {B : ℕ} {r x : Ticket} {bs : List Bool} {u : Run}

theorem snapHead (hi : B+4 ≤ 44) (eq : bs = readBits r B (46-B))
    (m : Models (Event.path k x) (Event.path k r) B u) (used : u ≠ .dark) :
    snapshotRole k B ((slotOf u).getD 0) r x =
      appendBits (runHead B bs B u) (suffixBits B u x) := by
  cases u with
  | dark => contradiction
  | initial d =>
    have same := (boundary m).1.mp rfl
    simp only [snapshotRole,slotOf,Option.getD,Nat.add_zero,same,
      initialTail le_rfl hi eq m,runHead,Terminal.initial,appendBits,Geometry.orient,
      Bool.false_eq_true,if_false,size,pow_zero,one_mul,sub_self,Int.zero_emod]
  | joins i d =>
    have e := snapSlot (i:=i) hi eq m rfl
    rw [joinTail le_rfl hi eq m] at e
    simpa only [Run.atSlot,lt_self_iff_false,if_false,if_true,runHead,activation,
      appendBits,List.cons_append,slotOf,Option.getD] using e
  | visit i =>
    have e := snapSlot (i:=i) hi eq m rfl
    rw [show 45-(B+i)=46-(B+i+1) by omega] at e
    simpa only [Run.atSlot,if_true,runHead,activation,appendBits,List.cons_append,
      List.nil_append,suffixBits,endPos,slotOf,Option.getD,spent] using e
  | send i =>
    have e := snapSlot (i:=i) hi eq m rfl
    rw [show 45-(B+i)=46-(B+i+1) by omega] at e
    simpa only [Run.atSlot,if_true,runHead,activation,appendBits,List.cons_append,
      List.nil_append,suffixBits,endPos,slotOf,Option.getD,spent] using e

#print axioms snapHead
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

import HT3LaunchLazyTally2752

/-! Iterate until the bottom request blocks or its caller stops at
a saved return. Each verified revisit consumes a parent slot. -/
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
  {a : Draw} {c d e : Nat → Nat} {i j k x y n draws pairs : Nat}

variable {start : MachineState} {done : MachineState → Prop}

/-- At an actual successful return the caller may accept the result,
or prove its own execution to the next lazy seek on this frame. -/
def Caller (m : Mode) (h : Hash) (s start : MachineState) (c : Nat → Nat) (j : Nat)
    (done : MachineState → Prop) : Prop :=
  ∀ {t d n draws pairs x y} {row : Draw},
    Tally m h s start t c d j n draws pairs x y false → 0 < pairs →
    row.j = j → Parked m s t d row →
    done t ∨ ∃ z e i k, Aside m h s t z d e j i k ∧ z.pc = seek m ∧
      z.getReg .x4 = addr j ∧ z.getReg .x7 = 0

theorem Service.shrink (p : Service m h s u t c d j n draws 1)
    (b : Aside m h s t z d e j x y) : capacity j - e j < capacity j - c j := by
  have lo := p.lo
  have hi := p.hi
  have cap := (b.inventory.lists j (by omega) (by omega)).bound
  have len := b.length.trans p.length
  omega

theorem Tally.finish {u : MachineState} {d : Nat → Nat} {n draws pairs x y : Nat}
    (p : Tally m h s start u c d j n draws pairs x y false) (q : Request m u d j)
    (r : Loaded m h seed ra sp s) (caller : Caller m h s start c j done) :
    ∃ z e steps tips hits i k blocked, Tally m h s start z c e j steps tips hits i k blocked ∧
      (blocked = false → done z ∧ ∃ row, row.j = j ∧ Parked m s z e row) := by
  obtain ⟨t,f,steps,tips,b,out⟩ := q.serve p.inventory r
  have total := p.add out
  rcases out.result with ⟨rfl,full⟩|⟨rfl,row,idx,park⟩
  · exact ⟨t,f,_,_,_,_,_,true,total,by simp⟩
  rcases caller total (Nat.zero_lt_succ _) idx park with stop | ⟨z,e,i,k,w,pc,frame,mode⟩
  · exact ⟨t,f,_,_,_,_,_,false,total,fun _ => ⟨stop,row,idx,park⟩⟩
  have next := out.again w pc frame mode
  have smaller := out.shrink w
  exact (total.caller w).finish next r caller
termination_by capacity j - d j
decreasing_by omega

theorem Request.repeat (p : Request m u c j) (inv : Inventory s u c)
    (r : Loaded m h seed ra sp s) (caller : Caller m h s u c j done) :
    ∃ z e steps tips hits i k blocked, Tally m h s u z c e j steps tips hits i k blocked ∧
      (blocked = false → done z ∧ ∃ row, row.j = j ∧ Parked m s z e row) :=
  (Tally.begin inv p.lo p.hi h m).finish p r caller

#print axioms Service.shrink
#print axioms Tally.finish
#print axioms Request.repeat
end Alias29.U2752.HT3.Launch.Group.Lazy

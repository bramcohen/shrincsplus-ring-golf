import SignLogCapLowerAlternating2752
import SignLogCapLowerFrameMove2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count cut addr)
open Uniform2752.JoinLabel (divisor)
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

open LowerFrames (leaf_index)
open LogHeads.Append (pointer)
open LowerFrames (base addr_nat count_le w)
open TopSeek.Deep (Changed)
open TopSeek (stateAddr incWord)
open WordMem
variable {l : Layer} {a : Account} {s t : MachineState} {i j step r : Nat} {x y : Word}

structure Control (s : MachineState) (i step : Nat) (cursor : Word) : Prop where
  index : TopSeek.word s (addr i) 24 = w step
  cur : TopSeek.word s (addr i) 28 = cursor

theorem Control.move (c : Control s i step x)
    (eq : t.getMem (addr i+24) = s.getMem (addr i+24)) : Control t i step x := by
  constructor
  · change (extractWord32 (t.getMem (addr i+24)) 0).zeroExtend 64 = _
    rw [eq]; exact c.index
  · change (extractWord32 (t.getMem (addr i+24)) 1).zeroExtend 64 = _
    rw [eq]; exact c.cur

theorem control_empty (f : Fields l i s) (hi : i < count l) : Control s i 0 0 := by
  have rd := TopSeek.word_eq_getWord32 (frame_low hi).1.align s
  exact ⟨(rd 24).trans ((congrArg (BitVec.zeroExtend 64) f.step).trans rfl),
    (rd 28).trans ((congrArg (BitVec.zeroExtend 64) f.cur).trans rfl)⟩

theorem control_next (ptr : s.getReg .x4 = addr i) (idx : s.getReg .x13 = w step)
    (small : step+1 < 2^32) (chg : Changed s t (incWord s)) :
    Control t i (step+1) 0 := by
  have saved := chg.stored
  rw [incWord,stateAddr,ptr,idx,show w step + 1 = w (step+1) from bv_ofNat_add _ _] at saved
  constructor
  · change (extractWord32 (t.getMem (addr i+24)) 0).zeroExtend 64 = _
    rw [saved,(extractWord32_replaceWord32_other _ _).2,(extractWord32_replaceWord32_same _ _).1]
    exact narrow (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact small)
  · change (extractWord32 (t.getMem (addr i+24)) 1).zeroExtend 64 = _
    rw [saved,(extractWord32_replaceWord32_same _ _).2]
    rfl

theorem Control.saved (c : Control s i step x) (ptr : s.getReg .x4 = addr i)
    (small : y.toNat < 2^32)
    (chg : Changed s t (replaceWord32 (s.getMem (stateAddr s)) 1 (y.truncate 32))) :
    Control t i step y := by
  have stored := chg.stored
  rw [stateAddr,ptr] at stored
  constructor
  · change (extractWord32 (t.getMem (addr i+24)) 0).zeroExtend 64 = _
    rw [stored,(extractWord32_replaceWord32_other _ _).2]; exact c.index
  · change (extractWord32 (t.getMem (addr i+24)) 1).zeroExtend 64 = _
    rw [stored,(extractWord32_replaceWord32_same _ _).2]; exact narrow small

theorem cursor_room (hi : j < count l) (le : r ≤ capacity l j) :
    (record l j r).toNat < 2^32 ∧ record l j r ≠ 0 := by
  have bound := past hi
  have low := (list_span hi.le).1
  have eq := record_num hi le
  exact ⟨by omega,by intro h; rw [h,show (0 : Word).toNat = 0 from rfl] at eq; omega⟩

theorem Lengths.small (len : Lengths a i step 1) (valid : Account.Valid l a)
    (h : i ∈ pairs l) : step+1 < 2^32 := by
  have inner := Finset.mem_Ico.mp h
  have bound := past (show 2*i < count l by omega)
  have lt := len.limit valid h
  unfold side at lt
  omega

#print axioms control_next
#print axioms Control.saved
#print axioms Lengths.small
end Alias29.U2752.LogHeap.Meter

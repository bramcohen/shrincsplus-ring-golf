import SignLogCapLowerAtRow2752
import SignLogCapLowerDispatch2752
import SignLogCapLowerFrameTest2752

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
variable {l : Layer} {a b : Account} {s t : MachineState} {i j step r v : Nat} {x : Word}

open TopSeek (startAt first_eq)
open LowerFrames (seekPC)
open TopSeek (loc Kept)
theorem Scanning.up (row : Scanning a s i step 0 0)
    (fs : Frames l a s) (valid : Account.Valid l a) (deep : i ∈ below l)
    (pc : s.pc = loc (seekPC l) 18) (ptr : s.getReg .x4 = addr (supplier i step)) :
    ∃ t, Steps SignerLog.image s 6 6 t ∧ t.pc = loc (seekPC l) 24 ∧
      Kept s t ∧ AtRow t i step 0 l := by
  have h := Finset.mem_Ico.mp deep
  have hp : i ∈ pairs l := Finset.mem_Ico.mpr ⟨by omega,h.2⟩
  have := adjacent i step
  have k : supplier i step < count l := by omega
  have j : partner i step < count l := by omega
  have parent : TopSeek.field s 20 = addr i := by
    rw [TopSeek.field,ptr,(fs.read _ (by omega) k).par,show supplier i step / 2 = i by omega]
  have sib : s.getReg .x4 ^^^ 64 = addr (partner i step) := by
    rw [ptr]; exact partner_addr h.2 step
  obtain ⟨t,run,pos,keep,node,draw,peer,idx,side,cursor⟩ :=
    (TopSeek.Deep.window l).resume pc (by rw [ptr]; exact LowerFrames.frame_span k)
      (by rw [parent]; exact LowerFrames.frame_span (show i < count l by omega))
      (by rw [sib]; exact LowerFrames.frame_span j)
  have small := row.len.small valid hp
  rw [parent,row.ctrl.index] at idx
  rw [parent,row.ctrl.index,side_eq (by omega)] at side
  rw [sib,first_eq,(fs.read _ (by omega) j).base] at cursor
  refine ⟨_,run,pos,keep,node.trans parent,peer.trans sib,draw.trans ptr,idx,side,?_⟩
  rw [cursor,record,show w (32*0) = 0#64 from rfl,BitVec.add_zero]

theorem Control.dispatch (c : Control s i step x)
    (fs : Frames l a s) (deep : i ∈ below l) (free : a.len i < capacity l i)
    (ptr : s.getReg .x4 = addr i) (root : s.getReg .x6 = addr 1)
    (mode : s.getReg .x7 = 0) (pc : s.pc = seekPC l) :
    ∃ t, Steps SignerLog.image s (if x != 0 then 15 else 18) (if x != 0 then 15 else 18) t ∧
      t.pc = loc (seekPC l) (if x != 0 then 24 else 0) ∧ TopSeek.Children s t := by
  have h := Finset.mem_Ico.mp deep
  have hi : i < count l := by omega
  have f := fs.read i (by omega) hi
  have join : TopSeek.tip s = false := by
    have eq := f.leaf ptr
    cases e : TopSeek.tip s
    · rfl
    · exact absurd (eq.mp e) (by omega)
  have live : TopSeek.live s = (x != 0) := by rw [TopSeek.live,TopSeek.field,ptr,c.cur]
  have out := TopSeek.Deep.dispatch pc (by rw [ptr]; exact LowerFrames.frame_span hi)
    (by rw [ptr,root]; exact nonroot h.1 hi) ((f.room hi ptr free.le).mpr free) join mode
  rw [live] at out
  exact out

#print axioms Scanning.up
#print axioms Control.dispatch
end Alias29.U2752.LogHeap.Meter

import SignLogCapLowerReenter2752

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
theorem Control.choose (c : Control s i step x) (fs : Frames l a s)
    (deep : i ∈ below l) (ptr : s.getReg .x4 = addr i) (small : step < 2^64) :
    TopSeek.draw s = addr (supplier i step) ∧ TopSeek.other s = addr (partner i step) := by
  have h := Finset.mem_Ico.mp deep
  apply child_addrs _ _ small
  · rw [TopSeek.field,ptr,(fs.read i (by omega) (by omega)).left,if_pos h.2]
  · rw [TopSeek.field,ptr,c.index]

theorem Idle.down (row : Idle a s i step) (fs : Frames l a s)
    (deep : i ∈ below l) (free : a.len i < capacity l i)
    (ptr : s.getReg .x4 = addr i) (root : s.getReg .x6 = addr 1)
    (mode : s.getReg .x7 = 0) (pc : s.pc = seekPC l) (valid : Account.Valid l a) :
    ∃ t, Steps SignerLog.image s 18 18 t ∧ t.pc = seekPC l ∧ Kept s t ∧
      t.getReg .x4 = addr (supplier i step) := by
  obtain ⟨t,path,pos,out⟩ := row.ctrl.dispatch fs deep free ptr root mode pc
  have h := Finset.mem_Ico.mp deep
  have := adjacent i step
  have hi : supplier i step < count l := by omega
  have len := valid.length _ (by omega : 2 ≤ supplier i step) hi
  rw [row.len.draw] at len
  have cap := past hi
  have draw := (row.ctrl.choose fs deep ptr (by omega)).1
  have live : TopSeek.live s = false := by rw [TopSeek.live,TopSeek.field,ptr,row.ctrl.cur]; rfl
  have batch : TopSeek.batch s = false := by rw [TopSeek.batch,mode]; rfl
  have node := out.frame
  rw [live,batch,draw] at node
  exact ⟨t,path,pos.trans (by cases l <;> rfl),out.toKept,node⟩

theorem Scanning.resume (row : Scanning a s i step r (record l (partner i step) r))
    (fs : Frames l a s) (deep : i ∈ below l) (free : a.len i < capacity l i)
    (ptr : s.getReg .x4 = addr i) (root : s.getReg .x6 = addr 1)
    (mode : s.getReg .x7 = 0) (pc : s.pc = seekPC l) (valid : Account.Valid l a) :
    ∃ t, Steps SignerLog.image s 15 15 t ∧ t.pc = loc (seekPC l) 24 ∧ Kept s t ∧
      AtRow t i step r l := by
  obtain ⟨t,path,pos,out⟩ := row.ctrl.dispatch fs deep free ptr root mode pc
  have h := Finset.mem_Ico.mp deep
  have pair : i ∈ pairs l := Finset.mem_Ico.mpr ⟨by omega,h.2⟩
  have := adjacent i step
  have hi : partner i step < count l := by omega
  have len := valid.length _ (by omega : 2 ≤ partner i step) hi
  rw [row.len.peer] at len
  have nz : record l (partner i step) r ≠ 0#64 := (cursor_room hi (row.le.trans len)).2
  have small : step < 2^64 := by have := row.len.small valid pair; omega
  obtain ⟨draw,peer⟩ := row.ctrl.choose fs deep ptr small
  have live : TopSeek.live s = true := by simp [TopSeek.live,TopSeek.field,ptr,row.ctrl.cur,nz]
  have node := out.frame
  simp only [live,Bool.true_or,if_true,ptr] at node
  simp [nz] at path pos
  have idx : TopSeek.field s 24 = w step := by rw [TopSeek.field,ptr,row.ctrl.index]
  have cur : TopSeek.field s 28 = record l (partner i step) r := by rw [TopSeek.field,ptr,row.ctrl.cur]
  exact ⟨t,path,pos,out.toKept,node,out.partner.trans peer,out.drawn.trans draw,
    out.step.trans idx,out.bit.trans ((congrArg TopSeek.side idx).trans (side_eq small)),
    out.cursor.trans cur⟩

#print axioms Idle.down
#print axioms Scanning.resume
end Alias29.U2752.LogHeap.Meter

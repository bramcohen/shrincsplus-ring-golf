import SignLogCapLowerReadSite2752
import SignLogCapLowerVisit2752
import SignLogCapLowerRest2752
import SignLogCapLowerUp2752
import SignLogCapLowerDispatch2752

namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr)
open LowerFrames (count_le addr_nat base seekPC)
open TopSeek (loc Kept full tip)
variable {l : Layer} {s : MachineState} {j n : Nat}

theorem FrameRead.room (f : FrameRead l j n s) (hi : j < count l)
    (ptr : s.getReg .x4 = addr j) (len : n ≤ capacity l j) :
    full s = false ↔ n < capacity l j := by
  rw [full,TopSeek.field,TopSeek.field,ptr,f.finish,f.limit]
  simp only [Bool.not_eq_false',BitVec.ult,decide_eq_true_eq,record_num hi len,heads_num hi]
  omega

theorem FrameRead.leaf (f : FrameRead l j n s) (ptr : s.getReg .x4 = addr j) :
    TopSeek.tip s = true ↔ count l/2 ≤ j := by
  rw [TopSeek.tip,TopSeek.field,ptr,f.left,beq_iff_eq]
  split
  next inner =>
    have := count_le l
    constructor
    · intro eq
      have h := congrArg BitVec.toNat eq
      rw [addr_nat (by omega),LowerFrames.base,show (0 : Word).toNat = 0 from rfl] at h
      omega
    · intro late; omega
  next late => exact iff_of_true rfl (by omega)

theorem FrameRead.visit (f : FrameRead l j n s) (lo : 2 ≤ j) (hi : j < count l)
    (ptr : s.getReg .x4 = addr j) (root : s.getReg .x6 = addr 1)
    (pc : s.pc = seekPC l) (len : n ≤ capacity l j) :
    (n = capacity l j ∧ ∃ t, Steps SignerLog.image s 5 5 t ∧ t.pc = LogHeads.missPC l ∧ Kept s t) ∨
    (n < capacity l j ∧ ∃ t, Steps SignerLog.image s 6 6 t ∧
      t.pc = loc (seekPC l) (if count l/2 ≤ j then 65 else 6) ∧
      t.getReg .x4 = addr j ∧ Kept s t) := by
  have span : TopSeek.Span (s.getReg .x4) 64 := by
    rw [ptr]; exact LowerFrames.frame_span hi
  have ne : s.getReg .x4 ≠ s.getReg .x6 := by
    rw [ptr,root]
    intro e
    have h := congrArg BitVec.toNat e
    rw [addr_nat (hi.trans_le (count_le l)).le,addr_nat (by decide : 1 ≤ 1984),LowerFrames.base,LowerFrames.base] at h
    omega
  rcases Nat.lt_or_eq_of_le len with free|eq
  · obtain ⟨t,run,pos,node,keep⟩ := free_visit pc span ne ((f.room hi ptr len).mpr free)
    simp only [f.leaf ptr] at pos
    exact .inr ⟨free,t,run,pos,node.trans ptr,keep⟩
  · have filled : full s = true := by
      have h := f.room hi ptr len
      cases e : full s
      · exact absurd (h.mp e) (by omega)
      · rfl
    exact .inl ⟨eq,full_exit pc span ne filled⟩
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr)
open LowerFrames (base addr_nat count_le w)
open WordMem
variable {l : Layer} {a b : Account} {s t : MachineState} {i j step r v : Nat} {x : Word}

open TopSeek (startAt first_eq)
structure AtRow (s : MachineState) (i step r : Nat) (l : Layer) : Prop where
  ptr : s.getReg .x4 = addr i
  peer : s.getReg .x8 = addr (partner i step)
  draw : s.getReg .x9 = addr (supplier i step)
  index : s.getReg .x13 = w step
  parity : s.getReg .x14 = w (step%2)
  cur : s.getReg .x16 = record l (partner i step) r

theorem nonroot (lo : 2 ≤ i) (hi : i < count l) : addr i ≠ addr 1 := by
  intro eq
  have h := congrArg BitVec.toNat eq
  rw [addr_nat (hi.trans_le (count_le l)).le,addr_nat (by decide : 1 ≤ 1984),base,base] at h
  omega

theorem AtRow.bounds (atRow : AtRow s i step r l)
    (fs : Frames l a s) (valid : Account.Valid l a) (deep : i ∈ below l)
    (row : Scanning a s i step r x) (mode : s.getReg .x7 = 0) (root : s.getReg .x6 = addr 1) :
    Bounds l (partner i step) (supplier i step) step r s := by
  have h := Finset.mem_Ico.mp deep
  have pair : i ∈ pairs l := Finset.mem_Ico.mpr ⟨by omega,h.2⟩
  obtain ⟨draw,peer⟩ := child_cap pair step
  have := adjacent i step
  have hi : i < count l := by omega
  have j : partner i step < count l := by omega
  have k : supplier i step < count l := by omega
  refine ⟨j,k,draw.trans peer.symm,?_,row.le,mode,?_,?_,?_,?_,?_,?_,
    atRow.index,atRow.parity,atRow.cur⟩
  · rw [peer]; exact row.len.limit valid pair
  · rw [atRow.ptr,root]; exact nonroot h.1 hi
  · rw [atRow.ptr]; exact LowerFrames.frame_span hi
  · rw [atRow.peer]; exact LowerFrames.frame_span j
  · rw [atRow.draw]; exact LowerFrames.frame_span k
  · rw [startAt,atRow.peer,first_eq]; exact (fs.read _ (by omega) j).base
  · rw [startAt,atRow.draw,first_eq]; exact (fs.read _ (by omega) k).base
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr)
open LowerFrames (base w)
open WordMem
variable {l : Layer} {a b : Account} {s t : MachineState} {i j step r v : Nat} {x : Word}

open TopSeek (first_eq)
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
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr)
open LowerFrames (w)
open WordMem
variable {l : Layer} {a b : Account} {s t : MachineState} {i j step r v : Nat} {x : Word}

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
end

end Alias29.U2752.LogHeap.Meter

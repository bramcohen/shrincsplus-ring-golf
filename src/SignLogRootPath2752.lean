import SignLogRootSeek2752
import SignLogPacket2752

/-! From a freshly initialized root to the first lower request in
the log signer. The descent needs room, links and inactive cursors,
independently of the capacities used to obtain them. -/
namespace Alias29.U2752.SignerLog.RootPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (site seekPC tipPC addr cut w count joins choose)
open LowerFrames.Packet (limb request query)
open TopSeek (loc Span root full word_eq_getWord32 seekCost)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

variable {s t u : MachineState} {l : Layer} {j : Nat}

structure Rows (l : Layer) (t : MachineState) : Prop where
  root : t.getReg .x6 = 0x92040
  batch : t.getReg .x7 = 0
  room : ∀ j, 2 ≤ j → j < count l →
    ((t.getWord32 (addr j + 4)).zeroExtend 64).ult
      ((t.getWord32 (addr j + 8)).zeroExtend 64) = true
  links : ∀ j, 1 ≤ j → j < count l →
    t.getWord32 (addr j + 16) =
      (if j < count l / 2 then ((w j <<< (7 : Nat)) + 0x92000) else 0).truncate 32 ∧
    t.getWord32 (addr j + 24) = 0 ∧ t.getWord32 (addr j + 28) = 0

theorem Rows.keep (r : Rows l t) (k : TopSeek.Kept t u) : Rows l u := by
  refine ⟨(k.regs _ (by decide)).trans r.root,(k.regs _ (by decide)).trans r.batch,?_,?_⟩
  · simpa only [MachineState.getWord32,MachineState.getMem,k.mem] using r.room
  · simpa only [MachineState.getWord32,MachineState.getMem,k.mem] using r.links

/-- The leftmost nonroot frames, including the last one. The deeper
HT1 has one extra join and reaches the first of its deep tips. -/
private def Spine (l : Layer) (j : Nat) : Prop :=
  2 ≤ j ∧ j < count l ∧ Span (addr j) 64 ∧ addr j ≠ 0x92040 ∧
  ((if j < count l / 2 then (w j <<< (7 : Nat)) + 0x92000 else 0).truncate 32).zeroExtend 64 =
    (if j = cut l then 0 else addr (2*j)) ∧ addr (2*j) ≠ 0

private theorem spine (l : Layer) (d : Nat) (bound : d ≤ joins l) :
    Spine l (2^(d+1)) ∧ (2^(d+1) = cut l ↔ d = joins l) := by
  have h : joins l ≤ 9 := by cases l <;> decide
  have check : ∀ i : Fin 10, i.val ≤ joins l →
      Spine l (2^(i.val+1)) ∧ (2^(i.val+1) = cut l ↔ i.val = joins l) := by
    unfold Spine Span
    cases l <;> decide +kernel
  exact check ⟨d,by omega⟩ bound

private theorem visit (ready : Rows l t) (hp : t.pc = seekPC l)
    (ptr : t.getReg .x4 = addr j) (ok : Spine l j) :
    ∃ u, Steps image t 6 6 u ∧ u.pc = loc (seekPC l) (if j = cut l then 65 else 6) ∧
      u.getReg .x4 = addr j ∧ TopSeek.Kept t u := by
  obtain ⟨lo,hi,span,away,child,pos⟩ := ok
  obtain ⟨left,_,_⟩ := ready.links j (by omega) hi
  have rd (off : Nat) : TopSeek.field t off =
      (t.getWord32 (addr j + w off)).zeroExtend 64 := by
    rw [TopSeek.field,ptr,word_eq_getWord32 span.1]
  have nr : root t = false := by
    rw [root,ptr,ready.root]
    exact beq_eq_false_iff_ne.mpr away
  have nf : full t = false := by
    rw [full,rd,rd]
    change (!((t.getWord32 (addr j + 4)).zeroExtend 64).ult
      ((t.getWord32 (addr j + 8)).zeroExtend 64)) = false
    rw [ready.room j lo hi]
    rfl
  have lf : TopSeek.field t 16 = if j = cut l then 0 else addr (2*j) := by
    rw [rd]
    change (t.getWord32 (addr j + 16)).zeroExtend 64 = _
    rw [left,child]
  have dest : LowerSeek.seekPC (seekPC l) t = if j = cut l then 65 else 6 := by
    by_cases last : j = cut l <;> simp [LowerSeek.seekPC,nr,nf,TopSeek.tip,lf,last]
    exact pos
  obtain ⟨a,run,here,frame,keep⟩ := RootSeek.seek (site l) hp (ptr.symm ▸ span)
  rw [dest] at here
  simp only [seekCost,nr,nf,Bool.false_eq_true,if_false] at run
  exact ⟨a,run,here,frame.trans ptr,keep⟩

private theorem descend (ready : Rows l t) (hp : t.pc = seekPC l)
    (ptr : t.getReg .x4 = addr j) (ok : Spine l j) (inner : j ≠ cut l) :
    ∃ u, Steps image t 18 18 u ∧ u.pc = seekPC l ∧ u.getReg .x4 = addr (2*j) ∧ TopSeek.Kept t u := by
  obtain ⟨a,run,here,frame,keep⟩ := visit ready hp ptr ok
  rw [if_neg inner] at here
  have next := ready.keep keep
  obtain ⟨lo,hi,span,_,child,_⟩ := ok
  obtain ⟨left,step,cur⟩ := next.links j (by omega) hi
  obtain ⟨u,join,pc,pos,same⟩ := (RootSeek.shared (site l)).first_child here frame next.batch span
    left step cur
  rw [child,if_neg inner] at pos
  exact ⟨_,run.trans join,pc,pos,keep.trans same⟩

private theorem follow (ready : Rows l t) (hp : t.pc = seekPC l)
    (ptr : t.getReg .x4 = addr 2) (d : Nat) (bound : d ≤ joins l) :
    ∃ u, Steps image t (18*d) (18*d) u ∧ u.pc = seekPC l ∧
      u.getReg .x4 = addr (2^(d+1)) ∧ TopSeek.Kept t u := by
  induction d with
  | zero => exact ⟨t,.refl _,hp,ptr,.refl _ _,rfl⟩
  | succ d ih =>
    obtain ⟨a,run,pc,frame,keep⟩ := ih (by omega)
    obtain ⟨ok,eq⟩ := spine l d (by omega)
    obtain ⟨u,step,here,pos,same⟩ := descend (ready.keep keep) pc frame ok (by omega)
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_succ]
    exact ⟨u,run.trans step,here,pos,keep.trans same⟩

private theorem to_tip (ready : Rows l t) (hp : t.pc = seekPC l) (ptr : t.getReg .x4 = addr 2) :
    ∃ u, Steps image t (18*joins l + 6) (18*joins l + 6) u ∧ u.pc = tipPC l ∧
      u.getReg .x4 = addr (cut l) ∧ TopSeek.Kept t u := by
  obtain ⟨a,run,pc,frame,keep⟩ := follow ready hp ptr (joins l) le_rfl
  obtain ⟨ok,eq⟩ := spine l (joins l) le_rfl
  obtain ⟨u,step,here,pos,same⟩ := visit (ready.keep keep) pc frame ok
  rw [if_pos (eq.mpr rfl)] at here
  rw [eq.mpr rfl] at pos
  exact ⟨u,run.trans step,here,pos,keep.trans same⟩

/-- Count every instruction from the root seek, including the last
branch into the tip. All memory is still unchanged. -/
theorem descent (ready : Rows l t) (pc : t.pc = seekPC l) (ptr : t.getReg .x4 = 0x92040) :
    ∃ u, Steps image t (19 + 18*joins l) (19 + 18*joins l) u ∧ u.pc = tipPC l ∧
      u.getReg .x4 = addr (cut l) ∧ TopSeek.Kept t u := by
  obtain ⟨left,step,cur⟩ := ready.links 1 le_rfl (by cases l <;> decide)
  rw [if_pos (by cases l <;> decide)] at left
  obtain ⟨v,start,atSeek,frame,k⟩ := (RootSeek.shared (site l)).initial_root pc ptr ready.root
    ready.batch (by unfold Span; decide) left step cur
  obtain ⟨u,run,here,pos,same⟩ := to_tip (ready.keep k) atSeek frame
  rw [show 19 + 18*joins l = 13 + (18*joins l + 6) by omega]
  exact ⟨u,start.trans run,here,pos,k.trans same⟩

/-- At root entry, s is the earlier state that supplied the index
and the three leaf records. -/
structure Payload (l : Layer) (s t : MachineState) : Prop where
  mode : t.getReg .x5 = 0
  packet : t.getReg .x10 = 0x2000
  size : t.getReg .x11 = 64
  output : t.getReg .x12 = 0x2040
  index : t.getMem 0x2008 = s.getMem 0xb2008
  triple : t.getWord32 (addr (cut l) + 40) = 0x80000
  header : t.getMem (addr (cut l) + 32) = choose l 0x100 0x1100 0x2100
  empty : t.getWord32 (addr (cut l) + 4) = t.getWord32 (addr (cut l) + 0)
  contents : ∀ i : Nat, i < 9 → limb t i = limb s i

theorem Payload.arrive (p : Payload l s t) (k : TopSeek.Kept t u) (pc : u.pc = tipPC l)
    (ptr : u.getReg .x4 = addr (cut l)) : TipPacket.Inputs l s u := by
  refine ⟨pc,ptr,(k.regs _ (by decide)).trans p.mode,(k.regs _ (by decide)).trans p.packet,
    (k.regs _ (by decide)).trans p.size,(k.regs _ (by decide)).trans p.output,
    (congrFun k.mem _).trans p.index,?_,?_,?_,?_⟩
  · simpa only [ptr,MachineState.getWord32,MachineState.getMem,k.mem] using p.triple
  · simpa only [ptr,MachineState.getMem,k.mem] using p.header
  · simpa only [ptr,MachineState.getWord32,MachineState.getMem,k.mem] using p.empty
  · simpa only [limb,MachineState.getMem,k.mem] using p.contents

/-- The HASH itself is the next instruction. It is not charged here. -/
theorem first_hash (rows : Rows l t) (p : Payload l s t) (pc : t.pc = seekPC l)
    (ptr : t.getReg .x4 = 0x92040) :
    ∃ u, Steps image t (49 + 18*joins l) (49 + 18*joins l) (request l u) ∧
      TopSeek.Kept t u ∧ TipPacket.Inputs l s u ∧
      Issued.QueryAt image (query l s) (request l u) := by
  obtain ⟨u,steps,here,pos,k⟩ := descent rows pc ptr
  have f := p.arrive k here pos
  rw [show 49 + 18*joins l = 19 + 18*joins l + 30 by omega]
  exact ⟨u,steps.trans (TipPacket.run f),k,f,TipPacket.at_hash f⟩

#print axioms descent
#print axioms first_hash
end Alias29.U2752.SignerLog.RootPath

import SignRouteTipBegin
import OwnerMatchedScan2752
import SignLowerRange

/-! Recover the first lower-tree list slot and the parent modulus
from the frames installed before the first descent. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (cut addr count lists seekPC)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1900000

variable {l : Layer} {s t u r : MachineState} {h : Hash}

def headSlot (l : Layer) := lists l (cut l)

theorem head_span (l : Layer) :
    0xc0000 ≤ (headSlot l).toNat ∧ (headSlot l).toNat ≤ 0xfcf000 ∧
      (headSlot l).toNat % 8 = 0 :=
  LowerFrames.list_span (by cases l <;> decide)

structure FirstSlot (l : Layer) (t : MachineState) : Prop where
  slot : TopHash.slot t = headSlot l
  start : TopHash.start t = headSlot l
  parent : TopHash.parent t = addr (cut l / 2)
  modulus : TopHash.modulus t = 1

private theorem narrow (l : Layer) :
    ((lists l (cut l)).truncate 32).zeroExtend 64 = headSlot l := by
  apply BitVec.eq_of_toNat_eq
  have bound := (head_span l).2.1
  unfold headSlot at *
  rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_setWidth]
  omega

theorem Landed.firstSlot (out : Landed h l u s t) (init : Initial l r u s) :
    FirstSlot l t := by
  obtain ⟨v,_,heap⟩ := init.ready.heap
  have n := heap.readback (cut l) (by cases l <;> decide) (by cases l <;> decide)
  have p := heap.readback (cut l / 2) (by cases l <;> decide) (by cases l <;> decide)
  have rd := TopSeek.word_eq_getWord32 (p := addr (cut l)) (by cases l <;> decide) s
  have rp := TopSeek.word_eq_getWord32 (p := addr (cut l / 2)) (by cases l <;> decide) s
  have par : TopHash.parent t = addr (cut l / 2) := by
    rw [TopHash.parent,out.node,out.mem _ (by unfold Away; cases l <;> decide)]
    refine (rd 20).trans ((congrArg (BitVec.zeroExtend 64) n.parent).trans ?_)
    cases l <;> rfl
  refine ⟨?_,?_,par,?_⟩
  · rw [TopHash.slot,out.node,out.mem _ (by unfold Away; cases l <;> decide)]
    have result := (rd 4).trans ((congrArg (BitVec.zeroExtend 64) n.finish).trans (narrow l))
    rw [TopSeek.word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero] at result
    exact result
  · rw [TopHash.start,out.node,out.mem _ (by unfold Away; cases l <;> decide)]
    have result := (rd 0).trans ((congrArg (BitVec.zeroExtend 64) n.start).trans (narrow l))
    rw [TopSeek.word,show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl,BitVec.add_zero] at result
    exact result
  · rw [TopHash.modulus,par,out.mem _ (by unfold Away; cases l <;> decide)]
    refine (rp 12).trans ((congrArg (BitVec.zeroExtend 64) p.modulus).trans ?_)
    cases l <;> rfl

theorem FirstSlot.space (data : FirstSlot l t) (ptr : t.getReg .x4 = addr (cut l)) :
    TopHash.Space t := by
  obtain ⟨lo,hi,al⟩ := head_span l
  have endMem : 0xfcf000 + 32 ≤ MEMORY_BYTES := by decide
  constructor
  · rw [ptr]; constructor <;> cases l <;> decide
  · rw [data.parent]; constructor <;> cases l <;> decide
  · rw [data.slot]; exact ⟨by omega,by omega,al⟩
  · rw [ptr,data.slot]; exact le_trans (by cases l <;> decide) lo
  · rw [data.parent,data.slot]; exact le_trans (by cases l <;> decide) lo

def matched (l : Layer) := LowerSeek.matchedIndex (seekPC l)
def codeBase (l : Layer) := OwnerMatched.origin (seekPC l) (matched l)

theorem site (l : Layer) : OwnerMatched.Site (seekPC l) (matched l) :=
  .lower (LowerFrames.site l)

open TopHash (stored slot)
open Uniform2752.JoinLabel (rem_val Fits divisor)

private theorem zeroLabel (x y : Word) : TopHash.residue 1 x y = 0 := by
  apply BitVec.eq_of_toNat_eq
  unfold TopHash.residue
  exact (rem_val (b := 1) (by unfold Fits; decide) _).trans (Nat.mod_one _)

private theorem halves (v : Word) :
    replaceWord32 (replaceWord32 v 0 ((0 : Word).truncate 32)) 1 ((0 : Word).truncate 32) = 0 := by
  change (((v &&& 0xffffffff00000000#64) ||| 0#64) &&& 0x00000000ffffffff#64) ||| 0#64 = 0#64
  rw [BitVec.or_zero,BitVec.or_zero,BitVec.and_assoc]
  exact BitVec.and_zero

/-- A reduced nonce-zero draw with an empty destination and a
modulus-one parent. The two first siblings share these conditions. -/
structure Vacant (l : Layer) (node dst : Word) (a : BitVec 256) (t : MachineState) : Prop where
  parsed : Parsed l t a
  nonce : t.getReg .x17 = 0
  ptr : t.getReg .x4 = node
  batch : t.getReg .x7 = 0
  dest : TopHash.slot t = dst
  start : TopHash.start t = dst
  modulus : TopHash.modulus t = 1
  space : TopHash.Space t

theorem Landed.vacant (out : Landed h l u s t) (data : FirstSlot l t) :
    Vacant l (addr (cut l)) (headSlot l) (firstAnswer l h u) t :=
  ⟨out.parsed,out.nonce,out.node,out.batch,data.slot,data.start,data.modulus,data.space out.node⟩

variable {node dst : Word} {a : BitVec 256}

/-- Both links, label and twin flag are zero. -/
theorem Vacant.store_mem (out : Vacant l node dst a t) (x : Word) :
    (stored t (codeBase l)).getMem x =
       if x = dst + 24 then 0
       else if x = dst + 16 then 0
       else if x = dst + 8 then high l a
       else if x = dst then a.extractLsb' 0 64
       else t.getMem x := by
  have raw : (stored t (codeBase l)).getMem x =
       if x = slot t + 24 then
         replaceWord32 (replaceWord32 (t.getMem (slot t + 24)) 0
           ((TopHash.residue (TopHash.modulus t) (t.getReg .x13) (t.getReg .x14)).truncate 32))
           1 ((0 : Word).truncate 32)
       else if x = slot t + 16 then
         replaceWord32 (replaceWord32 (t.getMem (slot t + 16)) 0
           ((t.getReg .x17).truncate 32)) 1 ((t.getReg .x18).truncate 32)
       else if x = slot t + 8 then t.getReg .x15
       else if x = slot t then t.getReg .x13
       else t.getMem x := by
    simp only [stored,SymState.toState_getMem,TopHash.store.res,memEval_cons,memEval_nil,
      Addr.eval,E.eval,UnOp.eval,BinOp.eval,BitVec.add_zero]
    rfl
  rw [raw,out.modulus,zeroLabel,out.dest,out.nonce,out.parsed.right,
    halves,halves,out.parsed.lo,out.parsed.hi]

theorem Vacant.store (out : Vacant l node dst a t) :
    Steps image t 18 33 (stored t (codeBase l)) ∧
    (stored t (codeBase l)).pc = TopSeek.loc (seekPC l) (matched l + 43) ∧
    RegsPreserved [.x8,.x9,.x16,.x19] t (stored t (codeBase l)) ∧
    (stored t (codeBase l)).getReg .x8 = dst ∧
    (stored t (codeBase l)).getReg .x16 = dst ∧
    TopTwins.Layout (stored t (codeBase l)) 0 := by
  have space := out.space
  have go := space.steps_shared (site l).pair
    (out.parsed.pc.trans (by cases l <;> rfl))
  let v := stored t (codeBase l)
  have regs : RegsPreserved [.x8,.x9,.x16,.x19] t v := SymState.regsPreserved rfl t _
  have f : v.getReg .x8 = dst := out.dest
  have p : v.getReg .x16 = dst := out.start
  have frame : v.getReg .x4 = t.getReg .x4 := regs _ (by decide)
  refine ⟨go,by cases l <;> rfl,regs,f,p,⟨?_,?_,?_⟩,?_,?_⟩
  · rw [p,←out.dest]; exact space.dest.align
  · rw [p,f]; rfl
  · rw [f,←out.dest]; exact space.dest.hi
  · rw [frame]; exact space.nodeFrame.align
  · rw [frame,p,←out.dest]; exact le_trans (Nat.add_le_add_left (by decide : 8 ≤ 64) _) space.nodeBefore

theorem Landed.store_mem (out : Landed h l u s t) (data : FirstSlot l t) (x : Word) :
    (stored t (codeBase l)).getMem x =
       if x = headSlot l + 24 then 0
       else if x = headSlot l + 16 then 0
       else if x = headSlot l + 8 then high l (firstAnswer l h u)
       else if x = headSlot l then (firstAnswer l h u).extractLsb' 0 64
       else t.getMem x :=
  (out.vacant data).store_mem x

theorem Landed.store (out : Landed h l u s t) (data : FirstSlot l t) :
    Steps image t 18 33 (stored t (codeBase l)) ∧
    (stored t (codeBase l)).pc = TopSeek.loc (seekPC l) (matched l + 43) ∧
    RegsPreserved [.x8,.x9,.x16,.x19] t (stored t (codeBase l)) ∧
    (stored t (codeBase l)).getReg .x8 = headSlot l ∧
    (stored t (codeBase l)).getReg .x16 = headSlot l ∧
    TopTwins.Layout (stored t (codeBase l)) 0 :=
  (out.vacant data).store

end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip

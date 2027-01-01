import SignLowerPacket
import SignLogTransport2752

/-! Run exactly the 30 ordinary instructions before the first lower
tip HASH on the failure-log image. Only the words read by this block
and its port registers are required. There is no assumption about the
old signer's capacities, heap, or counter. -/
namespace Alias29.U2752.SignerLog.TipPacket
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (tipPC addr cut choose w First)
open LowerFrames.Packet (block prepare request limb tag words query)
open Issued (QueryAt)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

variable {s t : MachineState} {l : Layer}

structure Inputs (l : Layer) (s t : MachineState) : Prop where
  pc : t.pc = tipPC l
  frame : t.getReg .x4 = addr (cut l)
  mode : t.getReg .x5 = 0
  packet : t.getReg .x10 = 0x2000
  size : t.getReg .x11 = 64
  output : t.getReg .x12 = 0x2040
  index : t.getMem 0x2008 = s.getMem 0xb2008
  triple : t.getWord32 (t.getReg .x4 + 40) = 0x80000
  header : t.getMem (t.getReg .x4 + 32) = choose l 0x100 0x1100 0x2100
  empty : t.getWord32 (t.getReg .x4 + 4) = t.getWord32 (t.getReg .x4 + 0)
  contents : ∀ i : Nat, i < 9 → limb t i = limb s i

theorem of_first (f : First l s t) : Inputs l s t :=
  ⟨f.pc,f.frame,f.mode,f.packet,f.size,f.output,f.index,f.triple,f.header,f.empty,f.contents⟩

private theorem code_at (l : Layer) : CodeAt image (tipPC l) LowerFrames.Packet.code := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem prepare_exec (l : Layer) :
    symRun { noAlias := true } LowerFrames.Packet.code (tipPC l) 31 = some (prepare l) := by cases l <;> rfl

private theorem triple (f : Inputs l s t) :
    (extractWord32 (t.getMem (t.getReg .x4 + 40#64)) 0).zeroExtend 64 = 0x80000#64 := by
  change TopSeek.word t (t.getReg .x4) 40 = _
  rw [TopSeek.word_eq_getWord32 (by rw [f.frame]; cases l <;> decide)]
  exact congrArg (BitVec.zeroExtend 64) f.triple

private theorem empty (f : Inputs l s t) :
    (extractWord32 (t.getMem (t.getReg .x4)) 1).zeroExtend 64 =
    (extractWord32 (t.getMem (t.getReg .x4)) 0).zeroExtend 64 := by
  have al : (t.getReg .x4).toNat % 8 = 0 := by rw [f.frame]; cases l <;> decide
  have h : TopSeek.word t (t.getReg .x4) 4 = TopSeek.word t (t.getReg .x4) 0 := by
    rw [TopSeek.word_eq_getWord32 al,TopSeek.word_eq_getWord32 al]
    exact congrArg (BitVec.zeroExtend 64) f.empty
  simp only [TopSeek.word,show alignToDword (w 4) = 0#64 from rfl,
    show alignToDword (w 0) = 0#64 from rfl,BitVec.add_zero] at h
  exact h

private theorem valid (f : Inputs l s t) : (prepare l).obligs t := by
  simp only [Result.obligs,prepare,block.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
    BinOp.eval,UnOp.eval,LoadKind.fromWord,f.packet]
  simp only [triple f]
  rw [f.frame]
  cases l <;> decide

theorem run (f : Inputs l s t) : Steps image t 30 30 (request l t) :=
  symRun_sound (prepare_exec l) (code_at l) t f.pc (valid f)

private theorem stores (f : Inputs l s t) (a : Word) :
    (request l t).getMem a =
      if a = 0x2000 then tag l t else if a = 0x2038 then limb t 7
      else if a = 0x2030 then limb t 6 else if a = 0x2028 then limb t 4
      else if a = 0x2020 then limb t 3 else if a = 0x2018 then limb t 1
      else if a = 0x2010 then limb t 0 else t.getMem a := by
  have head : t.getMem (t.getReg .x4 + 32#64) = choose l 0x100 0x1100 0x2100 := f.header
  simp only [request,Result.toState_getMem,prepare,block.res,memEval_cons,memEval_nil,Addr.eval,
    E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord,f.packet,head]
  simp only [triple f,empty f,BitVec.sub_self,BitVec.add_zero]
  rw [show (0#64 >>> ((5#64).toNat % 64)) <<< ((33#64).toNat % 64) = 0#64 by rfl,BitVec.or_zero]
  rfl

theorem outside (f : Inputs l s t) (a : Word) (ha : a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) :
    (request l t).getMem a = t.getMem a := by
  rw [stores f]
  split_ifs <;> first | rfl | (subst a; exact absurd ha (by decide))

theorem input (f : Inputs l s t) (j : Nat) (hj : j < 8) :
    (request l t).getMem (0x2000 + w (8*j)) = words l s j := by
  have eq (i : Nat) (hi : i < 9) : limb t i = limb s i := f.contents i hi
  have tag_eq : tag l t = tag l s := by
    rw [tag,tag,eq 2 (by decide),eq 5 (by decide),eq 8 (by decide)]
  rw [stores f,tag_eq,eq 7 (by decide),eq 6 (by decide),eq 4 (by decide),eq 3 (by decide),
    eq 1 (by decide),eq 0 (by decide)]
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  all_goals first | rfl | exact f.index

theorem at_hash (f : Inputs l s t) : QueryAt image (query l s) (request l t) := by
  have op := symRun_ecall (prepare_exec l) (code_at l) t (valid f) rfl
  have valid := hashArgumentsValid_of (request l t) 0x2000 0x2040 1 f.packet f.size f.output
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨op,f.mode,valid,hashInput_eq_mkQuery _ 0x2000 1 le_rfl _ f.packet f.size
    (by decide) (by decide) (input f)⟩

theorem reply_frame (f : Inputs l s t) (a : BitVec 256) (p : Word)
    (hp : p.toNat < 0x2000 ∨ 0x2060 ≤ p.toNat) :
    (writeHash (request l t) a).getMem p = t.getMem p := by
  have dst : (request l t).getReg .x12 = 0x2040 := f.output
  rw [writeHash,dst]
  simp only [MachineState.getMem_setPC,MachineState.writeWords]
  rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hp (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hp (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hp (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hp (by decide))]
  exact outside f p (by omega)

#print axioms run
#print axioms at_hash
#print axioms reply_frame
end Alias29.U2752.SignerLog.TipPacket

import SignLogInstaller2752
import SignLowerPacket

/-! See docs/reduction/SignLogFirstPacket2752.md. -/
namespace Alias29.U2752.LogHeap.Packet
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (tipPC w choose)
open LowerFrames.Packet (request limb tag query)
open Issued (QueryAt)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

variable {s t : MachineState} {l : Layer} {im : Image}

theorem placed (l : Layer) : CodeAt SignerLog.image (tipPC l) LowerFrames.Packet.code := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem prepare_exec (l : Layer) :
    symRun { noAlias := true } LowerFrames.Packet.code (tipPC l) 31 = some (LowerFrames.Packet.prepare l) := by cases l <;> rfl

private theorem triple (f : First l s t) :
    (extractWord32 (t.getMem (t.getReg .x4 + 40#64)) 0).zeroExtend 64 = 0x80000#64 := by
  change TopSeek.word t (t.getReg .x4) 40 = _
  rw [TopSeek.word_eq_getWord32 (by rw [f.frame]; cases l <;> decide)]
  exact congrArg (BitVec.zeroExtend 64) f.triple

private theorem empty (f : First l s t) :
    (extractWord32 (t.getMem (t.getReg .x4)) 1).zeroExtend 64 =
    (extractWord32 (t.getMem (t.getReg .x4)) 0).zeroExtend 64 := by
  have al : (t.getReg .x4).toNat % 8 = 0 := by rw [f.frame]; cases l <;> decide
  have h : TopSeek.word t (t.getReg .x4) 4 = TopSeek.word t (t.getReg .x4) 0 := by
    rw [TopSeek.word_eq_getWord32 al,TopSeek.word_eq_getWord32 al]
    exact congrArg (BitVec.zeroExtend 64) f.empty
  simp only [TopSeek.word,show alignToDword (w 4) = 0#64 from rfl,
    show alignToDword (w 0) = 0#64 from rfl,BitVec.add_zero] at h
  exact h

private theorem valid (f : First l s t) : (LowerFrames.Packet.prepare l).obligs t := by
  simp only [Result.obligs,LowerFrames.Packet.prepare,LowerFrames.Packet.block.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
    BinOp.eval,UnOp.eval,LoadKind.fromWord,f.packet]
  simp only [triple f]
  rw [f.frame]
  cases l <;> decide

theorem run (atCode : CodeAt im (tipPC l) LowerFrames.Packet.code) (f : First l s t) : Steps im t 30 30 (request l t) :=
  symRun_sound (prepare_exec l) atCode t f.pc (valid f)

private theorem stores (f : First l s t) (a : Word) :
    (request l t).getMem a =
      if a = 0x2000 then tag l t else if a = 0x2038 then limb t 7
      else if a = 0x2030 then limb t 6 else if a = 0x2028 then limb t 4
      else if a = 0x2020 then limb t 3 else if a = 0x2018 then limb t 1
      else if a = 0x2010 then limb t 0 else t.getMem a := by
  have head : t.getMem (t.getReg .x4 + 32#64) = choose l 0x100 0x1100 0x2100 := f.header
  simp only [request,Result.toState_getMem,LowerFrames.Packet.prepare,LowerFrames.Packet.block.res,memEval_cons,memEval_nil,Addr.eval,
    E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord,f.packet,head]
  simp only [triple f,empty f,BitVec.sub_self,BitVec.add_zero]
  rw [show (0#64 >>> ((5#64).toNat % 64)) <<< ((33#64).toNat % 64) = 0#64 by rfl,BitVec.or_zero]
  rfl

theorem outside (f : First l s t) (a : Word) (ha : a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) :
    (request l t).getMem a = t.getMem a := by
  rw [stores f]
  split_ifs <;> first | rfl | (subst a; exact absurd ha (by decide))

theorem input (f : First l s t) (j : Nat) (hj : j < 8) :
    (request l t).getMem (0x2000 + w (8*j)) = LowerFrames.Packet.words l s j := by
  have eq (i : Nat) (hi : i < 9) : limb t i = limb s i := f.contents i hi
  have tag_eq : tag l t = tag l s := by
    rw [tag,tag,eq 2 (by decide),eq 5 (by decide),eq 8 (by decide)]
  rw [stores f,tag_eq,eq 7 (by decide),eq 6 (by decide),eq 4 (by decide),eq 3 (by decide),
    eq 1 (by decide),eq 0 (by decide)]
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  all_goals first | rfl | exact f.index

theorem at_hash (atCode : CodeAt im (tipPC l) LowerFrames.Packet.code) (f : First l s t) : QueryAt im (query l s) (request l t) := by
  have op := symRun_ecall (prepare_exec l) atCode t (valid f) rfl
  have valid := hashArgumentsValid_of (request l t) 0x2000 0x2040 1 f.packet f.size f.output
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨op,f.mode,valid,hashInput_eq_mkQuery _ 0x2000 1 le_rfl _ f.packet f.size
    (by decide) (by decide) (input f)⟩

theorem reply_frame (f : First l s t) (a : BitVec 256) (p : Word)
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

end Alias29.U2752.LogHeap.Packet

namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
open Uniform2752.Digest (Place)
open LowerFrames (tipPC)
open LowerFrames.Packet (request query)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {s t old decoded : MachineState} {l : Layer} {n b : ℕ} {p : Place}

theorem away_packet {x : Word} (hx : Attached.Route.Keep retryExtra x) :
    x.toNat < 0x2000 ∨ 0x2060 ≤ x.toNat := by
  rcases hx with (d|d)|d|(d|⟨i,hi,e⟩)|c|a
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at d
    rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · omega
  · unfold Bitmap.Region at d
    omega
  · rcases d with d|(rfl|rfl)|pack
    · unfold SavedPath.region at d
      omega
    · decide
    · decide
    · have := pack.bounds; omega
  · have low := (region_band (q := x) (.inr (.inr ⟨i,hi,e⟩))).1
    omega
  · simp only [Attached.Route.Counter,List.mem_cons,List.not_mem_nil,or_false] at c
    rcases c with rfl|rfl|rfl|rfl|rfl <;> decide
  · rcases a with a|a|rfl
    · omega
    · omega
    · decide

def replied (l : Layer) (h : Hash) (s t : MachineState) :=
  writeHash (request l t) (h (query l s))

theorem packet_run (h : Hash) (f : LogHeap.First l s t) :
    Prefix image h (stop l) t (replied l h s t) 31 ∧
    TracePrefix h (stop l) t (replied l h s t) 31 [query l s] ∧
    LowerFrame t (replied l h s t) := by
  have placed : CodeAt (slice (tipPC l) LowerFrames.Packet.code) (tipPC l) LowerFrames.Packet.code :=
    slice_at (by cases l <;> decide) (by cases l <;> decide) (by cases l <;> decide)
  have clear : ∀ v : MachineState, (tipPC l).toNat ≤ v.pc.toNat →
      v.pc.toNat < (tipPC l).toNat + 4 * LowerFrames.Packet.code.length → ¬ stop l v := by
    intro v lo hi
    have band := And.intro lo hi
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  obtain ⟨x,y⟩ := (slice_run (LogHeap.Packet.placed l) clear
    (LogHeap.Packet.run placed f)).2.sound h
  have atHash := LogHeap.Packet.at_hash (LogHeap.Packet.placed l) f
  have go : ¬ stop l (request l t) := by
    have pc : (request l t).pc = tipPC l + 120 := rfl
    apply clear <;> rw [pc] <;> cases l <;> decide
  have a := Prefix.hash (h := h) go atHash.op atHash.mode atHash.valid
  have d := TracePrefix.hash (h := h) go atHash.op atHash.mode atHash.valid
  rw [atHash.input] at a d
  exact ⟨x.trans a,y.trans d,LowerFrame.of_full fun p hp =>
    LogHeap.Packet.reply_frame f _ p (away_packet hp)⟩

theorem open_first_hash (h : Hash)
    (req : Attached.Route.Request retryExtra old decoded p n b l s) :
    ∃ a t v k qs, Prefix image h (stop l) s (replied l h t v) (k+31) ∧
      TracePrefix h (stop l) s (replied l h t v) (k+31) (qs ++ [query l t]) ∧
      qs.length = LowerLeaf.All.blocks l ∧ k ≤ 4 + leafSteps l + 10 + setupCost l ∧
      LowerFrames.Leaf l (resultPC l) s a ∧ Leaf.Built l h a t ∧ LogHeap.First l t v ∧
      LowerFrame s (replied l h t v) := by
  obtain ⟨a,t,v,k,qs,x,y,len,cap,lead,out,first,_,_,_,fr⟩ := open_tip h req
  obtain ⟨z,w,last⟩ := packet_run h first
  exact ⟨a,t,v,k,qs,x.trans z,y.trans w,len,cap,lead,out,first,fr.trans last⟩

end Alias29.U2752.SignerLog.Scan.PathWindow

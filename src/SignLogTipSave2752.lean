import SignLogTipLanded2752
import SignLogIndexedFields2752
import SignLogStoreSite2752
import SignLogKeepBand2752

namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open LowerFrames (tipPC seekPC cut addr w)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false

variable {s t u v z : MachineState} {l : Layer} {a : BitVec 256} {h : Hash} {im : Image}

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

def headSlot (l : Layer) := LogHeap.lists l (LowerFrames.cut l)

theorem head_span (l : Layer) :
    0xc0000 ≤ (headSlot l).toNat ∧ (headSlot l).toNat ≤ 0xfcf000 ∧
      (headSlot l).toNat % 8 = 0 :=
  LogHeap.list_span (by cases l <;> decide)

structure FirstSlot (l : Layer) (t : MachineState) : Prop where
  slot : TopHash.slot t = headSlot l
  start : TopHash.start t = headSlot l
  parent : TopHash.parent t = addr (LowerFrames.cut l / 2)
  modulus : TopHash.modulus t = 1

private theorem narrow (l : Layer) :
    ((LogHeap.lists l (LowerFrames.cut l)).truncate 32).zeroExtend 64 = headSlot l := by
  apply BitVec.eq_of_toNat_eq
  have bound := (head_span l).2.1
  unfold headSlot at *
  rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_setWidth]
  omega

theorem first_slot (out : Tip.Landed h l u s t) (init : LogHeap.First l u s) :
    FirstSlot l t := by
  obtain ⟨v,_,heap⟩ := init.heap
  have n := heap.readback (LowerFrames.cut l) (by cases l <;> decide) (by cases l <;> decide)
  have p := heap.readback (LowerFrames.cut l / 2) (by cases l <;> decide) (by cases l <;> decide)
  have rd := TopSeek.word_eq_getWord32 (p := addr (LowerFrames.cut l)) (by cases l <;> decide) s
  have rp := TopSeek.word_eq_getWord32 (p := addr (LowerFrames.cut l / 2)) (by cases l <;> decide) s
  have par : TopHash.parent t = addr (LowerFrames.cut l / 2) := by
    rw [TopHash.parent,out.node,out.mem _ (by unfold Tip.Away; cases l <;> decide)]
    refine (rd 20).trans ((congrArg (BitVec.zeroExtend 64) n.parent).trans ?_)
    cases l <;> rfl
  refine ⟨?_,?_,par,?_⟩
  · rw [TopHash.slot,out.node,out.mem _ (by unfold Tip.Away; cases l <;> decide)]
    have result := (rd 4).trans ((congrArg (BitVec.zeroExtend 64) n.finish).trans (narrow l))
    rw [TopSeek.word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero] at result
    exact result
  · rw [TopHash.start,out.node,out.mem _ (by unfold Tip.Away; cases l <;> decide)]
    have result := (rd 0).trans ((congrArg (BitVec.zeroExtend 64) n.start).trans (narrow l))
    rw [TopSeek.word,show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl,BitVec.add_zero] at result
    exact result
  · rw [TopHash.modulus,par,out.mem _ (by unfold Tip.Away; cases l <;> decide)]
    refine (rp 12).trans ((congrArg (BitVec.zeroExtend 64) p.modulus).trans ?_)
    cases l <;> rfl

theorem FirstSlot.space (data : FirstSlot l t) (ptr : t.getReg .x4 = addr (LowerFrames.cut l)) :
    TopHash.Space t := by
  obtain ⟨lo,hi,al⟩ := head_span l
  have endMem : 0xfcf000 + 32 ≤ MEMORY_BYTES := by decide
  constructor
  · rw [ptr]; constructor <;> cases l <;> decide
  · rw [data.parent]; constructor <;> cases l <;> decide
  · rw [data.slot]; exact ⟨by omega,by omega,al⟩
  · rw [ptr,data.slot]; exact le_trans (by cases l <;> decide) lo
  · rw [data.parent,data.slot]; exact le_trans (by cases l <;> decide) lo


theorem first_vacant (out : Tip.Landed h l u s t) (init : LogHeap.First l u s) :
    Tip.Vacant l (addr (LowerFrames.cut l)) (headSlot l) (Tip.firstAnswer l h u) t := by
  have data := first_slot out init
  exact ⟨out.parsed,out.nonce,out.node,out.batch,data.slot,data.start,data.modulus,data.space out.node⟩

def scanBlocks : Layer → Walk.Blocks
  | .ht0 =>
    [(0x3b8c,[0x02880663,0x00083983,0x00d99e63,0x00883983,0x00f99a63]),
     (0x3bb0,[0x02080813,0xfd9ff06f,0x02040813,0x01022223,0xdc038ee3,0xfff38813]),
     (0x399c,[0x00020493])]
  | .ht1 =>
    [(0x46a0,[0x02880663,0x00083983,0x00d99e63,0x00883983,0x00f99a63]),
     (0x46c4,[0x02080813,0xfd9ff06f,0x02040813,0x01022223,0xd8038ee3,0xfff38813]),
     (0x4470,[0x00020493])]
  | .ht2 =>
    [(0x51a4,[0x02880663,0x00083983,0x00d99e63,0x00883983,0x00f99a63]),
     (0x51c8,[0x02080813,0xfd9ff06f,0x02040813,0x01022223,0xd8038ee3,0xfff38813]),
     (0x4f74,[0x00020493])]

theorem scans_old (l : Layer) : Walk.Placed Signer.image (scanBlocks l) := by
  cases l <;> refine ⟨?_,?_,?_,trivial⟩ <;>
    exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem scans_new (l : Layer) : Walk.Placed image (scanBlocks l) := by
  cases l <;> refine ⟨?_,?_,?_,trivial⟩ <;>
    exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem layout_agree {v w : MachineState} {n : Nat} (A : LogHeads.Agree v w)
    (h : TopTwins.Layout v n) : TopTwins.Layout w n := by
  have e4 := A.regs .x4 (by decide) (by decide)
  have e8 := A.regs .x8 (by decide) (by decide)
  have e16 := A.regs .x16 (by decide) (by decide)
  exact ⟨⟨by rw [e16]; exact h.aligned,by rw [e16,e8]; exact h.entries,by rw [e8]; exact h.room⟩,
    by rw [e4]; exact h.frameAligned,by rw [e4,e16]; exact h.before⟩

/-- The first insertion at a vacant tip frame on the installed image. The append word calls the
helper (the tip's parent is never the root), so x1 ends at `appendPC l + 4`; the saved state is
stated against `t` with that one register set. -/
theorem save_new {p dst : Word} (vacant : Tip.Vacant l p dst a t)
    (deep : TopHash.parent t ≠ t.getReg .x6) :
    ∃ z k, Steps image t k (k+15) z ∧ Quiet image (stop l) t z k ∧ k ≤ 27 ∧
      Tip.SavedAt l p dst a (t.setReg .x1 (LogHeads.appendPC l + 4)) z := by
  have below : p.toNat < dst.toNat := by
    have bound := vacant.space.nodeBefore
    rw [vacant.ptr,vacant.dest] at bound
    omega
  have upper : dst.toNat + 32 ≤ MEMORY_BYTES := vacant.dest ▸ vacant.space.dest.hi
  have small : MEMORY_BYTES < 2^64 := by decide
  obtain ⟨_,pc,kept,ptr,_,ready⟩ := vacant.store
  have pc0 : t.pc = Tip.codeBase l + 236 := vacant.parsed.pc.trans (by cases l <;> rfl)
  obtain ⟨run1,q1,A⟩ := LogHeads.StoreSite.store_plain vacant.space pc0 deep
  let v := TopHash.stored t (Tip.codeBase l)
  let v' := LogHeads.newNext l (TopHash.headed t (Tip.codeBase l))
  have node : v.getReg .x4 = p := (kept _ (by decide)).trans vacant.ptr
  have node' : v'.getReg .x4 = p := (A.regs .x4 (by decide) (by decide)).trans node
  have mode' : v'.getReg .x7 = 0 :=
    (A.regs .x7 (by decide) (by decide)).trans ((kept _ (by decide)).trans vacant.batch)
  have e8 : v'.getReg .x8 = dst := (A.regs .x8 (by decide) (by decide)).trans ptr
  have pc' : v'.pc = TopSeek.loc (seekPC l) (Tip.matched l + 43) := A.pc.trans pc
  obtain ⟨z,k,step,cap,w⟩ := OwnerMatched.scan (Tip.site l) pc' (layout_agree A ready)
  obtain ⟨y,res,flag,after⟩ := w.scan
  rcases res with ⟨_,same,unchanged⟩|⟨i,hi,_⟩
  case inr => omega
  have step' : Steps Signer.image v' (k+3) (k+3) z := by
    rw [mode'] at step
    exact step
  have test : Walk.test (scanBlocks l) 5 v'.pc := by
    rw [pc']
    cases l <;> decide +kernel
  obtain ⟨steps2,q2⟩ := Walk.transfer l (scans_old l) (scans_new l) test step' (by omega)
  have reg : RegsPreserved [.x8,.x9,.x16,.x19] (t.setReg .x1 (LogHeads.appendPC l + 4)) z := by
    intro j hj
    by_cases h1 : j = .x1
    · subst j
      rw [w.regs .x1 (by decide),LogHeads.newNext_x1,MachineState.getReg_setReg_eq (by decide)]
    rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1)]
    have h9 : j ≠ .x9 := by
      rintro rfl
      exact hj (by simp)
    by_cases flagReg : j = .x26
    · subst j
      exact flag.trans (same.trans ((A.regs .x26 (by decide) (by decide)).trans (kept _ hj)))
    exact (w.regs j (by simp only [List.mem_cons,List.not_mem_nil] at hj ⊢; tauto)).trans
      ((A.regs j h1 h9).trans (kept _ hj))
  have outside (x : Word)
      (gap : x.toNat < dst.toNat ∨ dst.toNat + 32 ≤ x.toNat) :
      v'.getMem x = t.getMem x := by
    have outside (d : Word) (hd : d.toNat < 32) : x ≠ dst + d := by
      intro e
      rw [e,BitVec.toNat_add_of_lt (by omega)] at gap
      omega
    rw [A.getMem,vacant.store_mem x,
      if_neg (outside _ (by decide)),if_neg (outside _ (by decide)),
      if_neg (outside _ (by decide)),if_neg (by rintro rfl; omega)]
  have start : (extractWord32 (z.getMem p) 0).zeroExtend 64 = dst := by
    have eq := w.start
    rw [node'] at eq
    rw [eq,outside _ (.inl below),←vacant.ptr]
    exact vacant.start
  have read (x : Word) (hx : x ≠ p) : z.getMem x = v'.getMem x :=
    (after x (by rw [node']; exact hx)).trans (unchanged x)
  have apart (d : Word) (hd : d.toNat < 32) : dst + d ≠ p := by
    intro e
    rw [← e,BitVec.toNat_add_of_lt (by omega)] at below
    omega
  have ne (d e : Word) (h : d ≠ e) : dst + d ≠ dst + e :=
    fun eq => h ((BitVec.add_right_inj _).mp eq)
  have ne0 (d : Word) (h : 0 ≠ d) : dst ≠ dst + d := by
    simpa using ne 0 d h
  have mem (x : Word) (hx : x ≠ p) :=
    ((read x hx).trans (A.getMem x)).trans (vacant.store_mem x)
  refine ⟨z,22+(k+3),?_,?_,by omega,?_,reg,?_,?_,start,?_,?_,?_,?_,?_,?_⟩
  · exact (run1.trans steps2).of_eq rfl (by omega)
  · exact LogHeads.StoreSite.Quiet.join q1 q2
  · rw [w.pc,OwnerMatched.destination,mode',if_pos rfl]
  · exact (w.regs _ (by decide)).trans e8
  · rw [w.cursor,mode',if_pos rfl,e8]
  · have endEq := w.newEnd
    rw [node',e8] at endEq
    exact endEq
  · rw [mem _ (by simpa using apart 0 (by decide)),if_neg (ne0 _ (by decide)),
      if_neg (ne0 _ (by decide)),if_neg (ne0 _ (by decide)),if_pos rfl]
  · rw [mem _ (apart _ (by decide)),if_neg (ne _ _ (by decide)),
      if_neg (ne _ _ (by decide)),if_pos rfl]
  · rw [mem _ (apart _ (by decide)),if_neg (ne _ _ (by decide)),if_pos rfl]
  · rw [mem _ (apart _ (by decide)),if_pos rfl]
  · intro x hx gap
    rw [MachineState.getMem_setReg]
    exact (read x hx).trans (outside x gap)

theorem saved_frame {node dest : Word} (out : Tip.SavedAt l node dest a t v)
    (ptr : 0x710e0 ≤ node.toNat ∧ node.toNat < 0xff6000)
    (arena : 0x710e0 ≤ dest.toNat ∧ dest.toNat + 32 ≤ 0xff6000) : LowerFrame t v := by
  apply LowerFrame.of_full
  intro x hx
  have band := (keep_band hx).2
  apply out.mem
  · rintro rfl
    omega
  · omega

theorem first_save (h : Hash) (f : LogHeap.First l u v) :
    ∃ t z k, Prefix image h (stop l) v z (31 + Tip.replySteps l + k) ∧
      TracePrefix h (stop l) v z (31 + Tip.replySteps l + k)
        (LowerFrames.Packet.query l u :: extraCalls l (replied l h u v)
          (h (LowerFrames.Packet.query l u))) ∧
      k ≤ 27 ∧ Tip.Landed h l u v t ∧
      Tip.SavedAt l (addr (LowerFrames.cut l)) (headSlot l) (Tip.firstAnswer l h u)
        (t.setReg .x1 (LogHeads.appendPC l + 4)) z ∧
      LowerFrame v z := by
  obtain ⟨pre,trace,_⟩ := packet_run h f
  obtain ⟨t,reply,qs,landed⟩ := land h f
  have deep : TopHash.parent t ≠ t.getReg .x6 := by
    rw [(first_slot landed f).parent,landed.root]
    cases l <;> decide
  obtain ⟨z,k,_,q,cap,out⟩ := save_new (first_vacant landed f) deep
  obtain ⟨steps,empty⟩ := q.sound h
  have fr : LowerFrame v t :=
    LowerFrame.of_full fun x hx => landed.mem x (away_packet hx)
  have saved' := saved_frame out (by cases l <;> decide)
    (by have bound := head_span l; omega)
  have saved : LowerFrame t z :=
    ⟨fun x hx => (saved'.route x hx).trans MachineState.getMem_setReg,
     fun i hi => (saved'.log i hi).trans MachineState.getMem_setReg⟩
  refine ⟨t,z,k,(pre.trans reply).trans steps,?_,cap,landed,out,fr.trans saved⟩
  simpa only [List.append_nil,List.cons_append,List.nil_append] using
    (trace.trans qs).trans empty

end Alias29.U2752.SignerLog.Scan.PathWindow

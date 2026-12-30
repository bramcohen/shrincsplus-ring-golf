import VerificationFixedHash
import SignLogTipSave2752
import OwnerMatched2752

/-!
The nonroot matched pair on the installed image (cost plan H7c, nonroot part).

`SignLogPairCall2752`/`SignLogNonroot2752` place the whole 60-word matched block, which no longer
matches the installed image at word 42 (the append word). Here the walk uses the 42 words before
it, the store site (`LogHeads.StoreSite.store_plain`: the helper call below depth one) and the
17 words after it.

* `nonroot_new`: from the matched word, at most `7n+55` steps (was `7n+51`) to a state `t`; the
  earlier `OwnerMatched.Inserted` holds for `restore v t`, which is `t` with x1 and x9 set back to
  their values at the start of the twin scan, and `Agree (restore v t) t`.

Hypotheses: those of `PathWindow.nonroot` and `deep : TopHash.parent s ≠ s.getReg .x6` (the
matched node's parent is not the root). Jointly satisfiable: any matched state of depth at least
two.
-/
namespace Alias29.U2752.SignerLog.Scan.PathWindow.Matched
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open LowerFrames (tipPC seekPC cut addr w)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open TopSeek (loc)
open Tip (matched codeBase)
open TopHash (pairState pairWords PairReady)
open OwnerMatched (at_entry request)
open TopTwins (charge endWord)
variable {l : Layer} {s t u : MachineState} {n m : Nat} {h : Hash}

open LogHeads (Agree)

theorem charge_le' (x : Word) : charge x ≤ 6 := by
  unfold charge
  split_ifs <;> decide

def headBlocks (l : Layer) : Walk.Blocks :=
  [(loc (seekPC l) (matched l),(OwnerMatched.code (matched l)).take 42)]

def tailBlocks (l : Layer) : Walk.Blocks :=
  [(loc (seekPC l) (matched l + 43),(OwnerMatched.code (matched l)).drop 43),
   (seekPC l,(LogHeap.Seek.words l).take 38)]

theorem head_code (l : Layer) :
    CodeAt image (loc (seekPC l) (matched l)) ((OwnerMatched.code (matched l)).take 42) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem head_old (l : Layer) : Walk.Placed Signer.image (headBlocks l) := by
  cases l <;> refine ⟨?_,trivial⟩ <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem head_new (l : Layer) : Walk.Placed image (headBlocks l) := ⟨head_code l,trivial⟩

theorem tail_old (l : Layer) : Walk.Placed Signer.image (tailBlocks l) := by
  cases l <;> refine ⟨?_,?_,trivial⟩ <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem tail_new (l : Layer) : Walk.Placed image (tailBlocks l) := by
  cases l <;> refine ⟨?_,?_,trivial⟩ <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem pair_prep_paid (pc : s.pc = loc (seekPC l) (matched l)) (ready : PairReady s) :
    Steps image s 13 13 (pairState s (codeBase l)) ∧
    Quiet image (stop l) s (pairState s (codeBase l)) 13 := by
  have go : ¬ stop l s := by unfold stop; rw [pc]; cases l <;> decide
  have op : fetch image s = some (.base (.BEQ .x4 .x6 576)) :=
    (CodeAt.fetch_at (head_code l) 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)).trans rfl
  have here : s.pc = codeBase l + 136 := pc.trans at_entry.symm
  have step : ordinaryStep s (.base (.BEQ .x4 .x6 576)) = some (s.setPC (codeBase l+140)) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,here,
      BitVec.add_assoc,beq_false_of_ne ready.nonroot,Bool.false_eq_true,if_false]
    rfl
  have run := symRun_reloc TopHash.pair rfl (Tip.site l).pair.prepare (s.setPC (codeBase l+140))
    rfl ((Oblig.all_setPC s _ _).mpr ready.valid)
  rw [bv_reloc_off _ _ _ 188 (by simp [TopHash.pair.res,E.eval]),SymState.toState_setPC_base] at run
  have ok : Walk.test (headBlocks l) 12 (s.setPC (codeBase l+140)).pc := by
    change Walk.test (headBlocks l) 12 (codeBase l+140)
    cases l <;> decide +kernel
  obtain ⟨steps,quiet⟩ := Walk.transfer l (head_old l) (head_new l) ok run le_rfl
  exact ⟨.step op step steps,.step go op step quiet⟩

#print axioms pair_prep_paid

theorem pair_prep' (pc : s.pc = loc (seekPC l) (matched l)) (ready : PairReady s) :
    Quiet image (stop l) s (pairState s (codeBase l)) 13 :=
  (pair_prep_paid pc ready).2

#print axioms pair_prep'

theorem fixed_tail {d b k c limit : Nat}
    (start : FixedSegment image h (Eq u) s b d) (run : Steps image u k c t)
    (le : d+c ≤ limit) : FixedSegment image h (Eq t) s b limit := by
  have last : FixedSegment image h (Eq t) u 0 c := by
    simpa only [Nat.add_zero] using
      (FixedSegment.steps run (FixedSegment.next (h := h) (post := Eq t) rfl))
  exact (start.bind (b' := 0) (o' := c) (final := Eq t) (fun _ e => e ▸ last)).weaken
    (by omega) le

#print axioms fixed_tail

theorem pair_call_paid (h : Hash) (pc : s.pc = loc (seekPC l) (matched l)) (ready : PairReady s) :
    let u := writeHash (pairState s (codeBase l)) (h (request s))
    Prefix image h (stop l) s u 14 ∧ TracePrefix h (stop l) s u 14 [request s] ∧
      FixedSegment image h (Eq u) s (request s).blocks 13 := by
  obtain ⟨run,quiet⟩ := pair_prep_paid pc ready
  have prep := quiet.sound h
  have call := ready.call_shared (Tip.site l).pair (pc.trans at_entry.symm)
  have op : fetch image (pairState s (codeBase l)) = some (.base .ECALL) := by
    refine (CodeAt.fetch_at (head_code l) 13 0x73 rfl _ ?_).trans rfl
    change codeBase l + 188 = _
    rw [← at_entry,BitVec.add_assoc]
    rfl
  have go : ¬ stop l (pairState s (codeBase l)) := by
    have pos : (pairState s (codeBase l)).pc = codeBase l + 188 := rfl
    unfold stop
    rw [pos]
    cases l <;> decide
  have ask := Prefix.hash (h := h) go op call.ports.mode call.valid
  have trace := TracePrefix.hash (h := h) go op call.ports.mode call.valid
  have input : hashInput (pairState s (codeBase l)) = request s := call.input
  rw [input] at ask trace
  refine ⟨prep.1.trans ask,prep.2.trans trace,?_⟩
  have paid := FixedSegment.steps run (FixedSegment.hash op call.ports.mode call.valid
    (FixedSegment.next (h := h) (post := Eq _) rfl))
  rw [input,Nat.add_zero,Nat.add_zero] at paid
  exact paid

#print axioms pair_call_paid

theorem pair_call' (h : Hash) (pc : s.pc = loc (seekPC l) (matched l)) (ready : PairReady s) :
    let u := writeHash (pairState s (codeBase l)) (h (request s))
    Prefix image h (stop l) s u 14 ∧ TracePrefix h (stop l) s u 14 [request s] := by
  obtain ⟨p,q,_⟩ := pair_call_paid h pc ready
  exact ⟨p,q⟩

#print axioms pair_call'

theorem scan_new_paid (oracle : Hash) (pc : s.pc = loc (seekPC l) (matched l+43))
    (h : TopTwins.Layout s n) :
    ∃ t k, Prefix image oracle (stop l) s t (k+charge (s.getReg .x7)) ∧
      TracePrefix oracle (stop l) s t (k+charge (s.getReg .x7)) [] ∧ k ≤ 7*n+2 ∧
      Steps image s (k+charge (s.getReg .x7)) (k+charge (s.getReg .x7)) t ∧
      OwnerMatched.Scanned (seekPC l) (matched l) s t n := by
  let base := loc (seekPC l) (matched l+43)
  let xs := TopTwins.code.take 11
  have localCode : TopTwins.ScanAt (slice base xs) base :=
    slice_at (by unfold base; cases l <;> decide) (by unfold base; cases l <;> decide)
      (by unfold base xs; cases l <;> decide)
  have placed : TopTwins.ScanAt image base := by
    unfold base
    cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have clear : ∀ a : MachineState, base.toNat ≤ a.pc.toNat →
      a.pc.toNat < base.toNat + 4 * xs.length → ¬ stop l a := by
    intro a lo hi
    have band := And.intro lo hi
    unfold base xs at band
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  obtain ⟨u,k,loop,bound,atEnd,kept,out⟩ := h.toReady.scan_shared localCode pc
  obtain ⟨p,q⟩ := (slice_run placed clear loop).2.sound oracle
  have frame : TopTwins.Frame u := by
    constructor <;> rw [kept .x4 (by decide)]
    exacts [h.frame.aligned,h.frame.room]
  have pos : u.pc = loc (seekPC l) (matched l+54) := atEnd.trans (OwnerMatched.shift 11)
  obtain ⟨t,steps,w⟩ := OwnerMatched.finish (Tip.site l) pos frame
  have ok : Walk.test (tailBlocks l) 6 u.pc := by rw [pos]; cases l <;> decide +kernel
  obtain ⟨finish,done⟩ := (Walk.transfer l (tail_old l) (tail_new l) ok steps (charge_le' _))
  rw [kept .x7 (by decide)] at done finish
  obtain ⟨r,c⟩ := done.sound oracle
  have word : t.getMem (s.getReg .x4) = endWord s := by
    rw [w.mem,kept .x4 (by decide),if_pos rfl,endWord,endWord,
      kept .x4 (by decide),kept .x8 (by decide),h.unchanged out]
  refine ⟨t,k,p.trans r,q.trans c,bound,((slice_run placed clear loop).1.trans finish),by rw [w.pc,kept .x7 (by decide)],
    kept.trans w.regs (fun _ h => h) (by decide),?_,?_,?_,u,out,w.regs _ (by decide),?_⟩
  · rw [w.cursor,kept .x7 (by decide),kept .x8 (by decide)]
  · rw [word,endWord]
    exact (WordMem.extractWord32_replaceWord32_other _ _).2
  · have lim : MEMORY_BYTES < 2^32 := by decide
    have room := h.room
    have d : (32 : Word).toNat = 32 := rfl
    rw [word,endWord,(WordMem.extractWord32_replaceWord32_same _ _).2,
      BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    rfl
  · intro z hz
    rw [w.mem,kept .x4 (by decide),if_neg hz]

#print axioms scan_new_paid

theorem scan_new (oracle : Hash) (pc : s.pc = loc (seekPC l) (matched l+43))
    (h : TopTwins.Layout s n) :
    ∃ t k, Prefix image oracle (stop l) s t (k+charge (s.getReg .x7)) ∧
      TracePrefix oracle (stop l) s t (k+charge (s.getReg .x7)) [] ∧ k ≤ 7*n+2 ∧
      OwnerMatched.Scanned (seekPC l) (matched l) s t n := by
  obtain ⟨t,k,p,q,b,_,r⟩ := scan_new_paid oracle pc h
  exact ⟨t,k,p,q,b,r⟩

#print axioms scan_new

/-- `t` with x1 and x9 set back to their values in `v`. -/
def restore (v t : MachineState) : MachineState :=
  (t.setReg .x1 (v.getReg .x1)).setReg .x9 (v.getReg .x9)

theorem restore_agree (v t : MachineState) : Agree (restore v t) t := by
  refine ⟨rfl,rfl,fun r h1 h9 => ?_⟩
  unfold restore
  rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h9),MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1)]

theorem outcome_agree {v v' u : MachineState} (A : Agree v v') (o : TopTwins.Outcome v' u n) :
    TopTwins.Outcome v u n := by
  have e8 := A.regs .x8 (by decide) (by decide)
  have e13 := A.regs .x13 (by decide) (by decide)
  have e15 := A.regs .x15 (by decide) (by decide)
  have e16 := A.regs .x16 (by decide) (by decide)
  have e26 := A.regs .x26 (by decide) (by decide)
  have em := A.getMem
  simp only [TopTwins.Outcome,TopTwins.Miss,TopTwins.Twin,TopTwins.Marked,TopTwins.slot,
    e8,e13,e15,e16,e26,em] at o ⊢
  exact o

theorem scanned_restore {v v' t : MachineState} (A : Agree v v')
    (d : OwnerMatched.Scanned (seekPC l) (matched l) v' t n) :
    OwnerMatched.Scanned (seekPC l) (matched l) v (restore v t) n := by
  have e4 := A.regs .x4 (by decide) (by decide)
  have e7 := A.regs .x7 (by decide) (by decide)
  have e8 := A.regs .x8 (by decide) (by decide)
  have g (r : Reg) (h1 : r ≠ .x1) (h9 : r ≠ .x9) : (restore v t).getReg r = t.getReg r :=
    ((restore_agree v t).regs r h1 h9).symm
  obtain ⟨y,out,flag,mem⟩ := d.scan
  refine ⟨?_,?_,?_,?_,?_,⟨y,outcome_agree A out,?_,?_⟩⟩
  · rw [show (restore v t).pc = t.pc from rfl,d.pc,e7]
  · intro r hr
    by_cases h1 : r = .x1
    · subst r; unfold restore
      rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide),MachineState.getReg_setReg_eq (by decide)]
    by_cases h9 : r = .x9
    · subst r; unfold restore
      rw [MachineState.getReg_setReg_eq (by decide)]
    rw [g r h1 h9,d.regs r hr,A.regs r h1 h9]
  · rw [g _ (by decide) (by decide),d.cursor,e7,e8]
  · rw [show (restore v t).getMem = t.getMem from rfl,← e4,d.start,A.getMem]
  · rw [show (restore v t).getMem = t.getMem from rfl,← e4,d.newEnd,e8]
  · rw [g _ (by decide) (by decide),flag]
  · intro z hz
    exact mem z (by rw [e4]; exact hz)

/-- From the HASH answer: the shared reply in the earlier image (11 steps), then the store site
(22 steps). `v` is the earlier reply result, so `Fresh` and `Receipt` hold for it. -/
theorem reply_new (pc : s.pc = loc (seekPC l) (matched l)) (pair : PairReady s)
    (table : HT3.Matched.Table s n m) (deep : TopHash.parent s ≠ s.getReg .x6) (a : BitVec 256) :
    ∃ v u, Steps image (writeHash (pairState s (codeBase l)) a) 33 51 u ∧
      Quiet image (stop l) (writeHash (pairState s (codeBase l)) a) u 33 ∧
      u.pc = loc (seekPC l) (matched l + 43) ∧ HT3.Matched.Fresh s v a n m ∧
      OwnerMatched.Receipt s v a ∧ Agree v u := by
  obtain ⟨run,next,data⟩ := pair.reply_shared (Tip.site l).pair (pc.trans at_entry.symm) a
  obtain ⟨space,_,_⟩ := table.space.move data.toFrame
  have pos : (writeHash (pairState s (codeBase l)) a).pc = loc (seekPC l) (matched l+14) := by
    change codeBase l + 188 + 4 = _
    rw [← OwnerMatched.shift 14,← at_entry,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have test : Walk.test (headBlocks l) 11 (writeHash (pairState s (codeBase l)) a).pc := by
    rw [pos]; cases l <;> decide +kernel
  obtain ⟨r1,q1⟩ := Walk.transfer l (head_old l) (head_new l) test run le_rfl
  have small : MEMORY_BYTES < 2^64 := by decide
  have lo := table.space.nodeFrame.lo
  have hi := table.space.nodeFrame.hi
  have deep' : TopHash.parent (TopHash.pairResult s (codeBase l) a) ≠
      (TopHash.pairResult s (codeBase l) a).getReg .x6 := by
    have x4e : (TopHash.pairResult s (codeBase l) a).getReg .x4 = s.getReg .x4 :=
      data.toFrame.regs .x4 (by decide)
    have x6e : (TopHash.pairResult s (codeBase l) a).getReg .x6 = s.getReg .x6 :=
      data.toFrame.regs .x6 (by decide)
    have me : (TopHash.pairResult s (codeBase l) a).getMem (s.getReg .x4 + 16) =
        s.getMem (s.getReg .x4 + 16) := data.toFrame.mem (s.getReg .x4 + 16)
      (.inr (by rw [BitVec.toNat_add_of_lt (by change _ + 16 < _; omega)]; change _ ≤ _ + 16; omega))
    unfold TopHash.parent
    rw [x4e,me,x6e]
    exact deep
  obtain ⟨r2,q2,A⟩ := LogHeads.StoreSite.store_plain space next deep'
  obtain ⟨t,old,tpc,f,r⟩ := OwnerMatched.reply (Tip.site l) pc pair table a
  have e : t = TopHash.stored (TopHash.pairResult s (codeBase l) a) (codeBase l) :=
    Steps.det old (run.trans (space.steps_shared (Tip.site l).pair next))
  subst e
  exact ⟨_,_,r1.trans r2,LogHeads.StoreSite.Quiet.join q1 q2,A.pc.trans tpc,f,r,A⟩

theorem nonroot_new (h : Hash) (pc : s.pc = loc (seekPC l) (matched l))
    (pair : PairReady s) (table : HT3.Matched.Table s n m)
    (deep : TopHash.parent s ≠ s.getReg .x6) :
    ∃ v t k, Prefix image h (stop l) s t k ∧ TracePrefix h (stop l) s t k [request s] ∧
      k ≤ 7*n+55 ∧
      OwnerMatched.Inserted (seekPC l) (matched l) s (restore v t) (h (request s)) n m ∧
      Agree (restore v t) t := by
  obtain ⟨p,q⟩ := pair_call' h pc pair
  obtain ⟨v,u,_,quiet,upc,f,r,A⟩ := reply_new pc pair table deep (h (request s))
  obtain ⟨x,y⟩ := quiet.sound h
  obtain ⟨t,k,last,trace,bound,done⟩ := scan_new h upc (layout_agree A f.layout)
  refine ⟨v,t,_,(p.trans x).trans last,(q.trans y).trans trace,?_,
    OwnerMatched.insert table f r (scanned_restore A done),restore_agree v t⟩
  have := charge_le' (u.getReg .x7)
  omega


end Alias29.U2752.SignerLog.Scan.PathWindow.Matched

import SignLogMatchedWalk2752
import SignLogHeapRuleMatch2752

/-!
Phase rule 5 of the paid traversal, nonroot part, machine side (cost plan H6b): one run of the
matched word at a join below the root children realizes the logical successor.

* `OwnerMatched.insert_sharp` restates `OwnerMatched.insert` keeping two facts that `Inserted`
  drops: the one old cell the twin scan flags is the first equal slot (`TwinSpec`), its whole
  dword becomes `TopTwins.flag` of its old value, and every other dword above the reply area is
  kept. The result is the exit `Logical.Stored` of `SignLogHeapRuleMatch2752`.
* `PathWindow.nonroot_stored` is `PathWindow.Matched.nonroot_new` (the installed image, where the
  append word calls the shared helper) with that exit: at most `7n+55` steps and one call, the pair
  request. `Inserted` holds for a state that differs from the end state only in x1 and x9
  (`LogHeads.Agree`); `stored_agree` moves `Stored` across that difference. It takes the parent
  test `TopHash.parent s ≠ x6` and `0x2060 ≤ x4`.
* `MatchAt.deep_parent`, `MatchAt.low_frame` derive both from `MatchAt` at `a ≥ 4`.
* `Logical.MatchAt.run`: from `MatchAt` at a join `a ≥ 4`, the run reaches the resume word
  realizing `H.matched l li ri v tw` with `v` the reply to `pairQuery l I H li ri` and
  `tw = firstTwin`, after the single call `pairQuery l I H li ri`.

No hypotheses beyond `MatchAt` and `4 ≤ a`; both side conditions are derived from them.
-/

namespace Alias29.U2752.OwnerMatched
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {b : Word} {i n m : Nat} {s t u : MachineState}
open TopTwins (charge endWord)
open TopHash HT3.Matched
variable {a : BitVec 256}

/-- `insert`, keeping which old cell the scan flags. -/
theorem insert_sharp (h : Table s n m) (f : Fresh s u a n m) (r : Receipt s u a)
    (done : Scanned b i u t n) (low : 0x2060 ≤ (s.getReg .x4).toNat) :
    ∃ tw, LogHeap.Logical.Stored s t a n m tw ∧ LogHeap.Logical.TwinSpec s a n tw ∧ Inserted b i s t a n m := by
  have ins := insert h f r done
  obtain ⟨v,parsed,pos,entry⟩ := f.saved
  have before := h.before
  have bound := h.space.dest.hi
  have small : MEMORY_BYTES < 2^64 := by decide
  have count := h.count
  have early (z : Word) (away : z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat)
      (last : z.toNat < (slot s).toNat ∨ (slot s).toNat+32 ≤ z.toNat) : u.getMem z = s.getMem z := by
    rw [entry.mem _ (by rw [pos]; exact last),parsed.mem z away]
  have d24 : (slot s + 24).toNat = (slot s).toNat + 24 := BitVec.toNat_add_of_lt (by
    change (slot s).toNat + 24 < 2^64; omega)
  obtain ⟨y,out,x26,mem⟩ := done.scan
  have edge : t.getMem (slot s + 24) = y.getMem (slot s + 24) :=
    mem _ (by rw [f.frame]; intro eq; rw [eq] at d24; omega)
  rcases out with ⟨miss,reg,same⟩ | ⟨j,hj,miss,hit,mark⟩
  · refine ⟨none,⟨(fun r hr => ins.regs r (fun e => hr (List.mem_cons_of_mem _ e))),?_,ins.startEq,ins.endEq,ins.record,?_,(fun _ e => by cases e),
      (fun _ e => by cases e),?_,ins.receipt.tree⟩,?_,ins⟩
    · rw [x26,reg,entry.kept _ (by decide),parsed.regs _ (by decide)]; rfl
    · rw [edge,same,← pos,entry.twin]; rfl
    · intro z hi nx last _
      rw [mem z (by rw [f.frame]; exact nx),same,early z hi last]
    · exact fun k hk eq => miss k hk ((f.twin h hk).mpr eq)
  · have addr := h.old hj
    have prev : (old s j+24).toNat = (old s j).toNat + 24 := by
      rw [BitVec.toNat_add_of_lt (by change (old s j).toNat + 24 < 2^64; omega)]; rfl
    have addrEq : TopTwins.slot u j = old s j := by rw [TopTwins.slot,f.cursor]; rfl
    refine ⟨some j,⟨(fun r hr => ins.regs r (fun e => hr (List.mem_cons_of_mem _ e))),?_,ins.startEq,ins.endEq,ins.record,?_,(fun k e => by cases e; exact hj),
      fun k e => ?_,?_,ins.receipt.tree⟩,?_,ins⟩
    · exact x26.trans mark.1
    · rw [edge,mark.2,f.record,if_pos rfl]
      exact (WordMem.extractWord32_replaceWord32_same _ _).2
    · cases e
      rw [mem _ (by rw [f.frame]; intro eq; rw [eq] at prev; omega),mark.2,f.record,addrEq,
        if_neg (by intro eq; have := congrArg BitVec.toNat eq; rw [prev,d24] at this; omega),if_pos rfl,
        early _ (.inr (by omega)) (.inl (by omega))]
    · intro z hi nx last tw
      have nt := tw j rfl
      rw [mem z (by rw [f.frame]; exact nx),mark.2,f.record,addrEq,
        if_neg (by intro eq; rw [eq,d24] at last; omega),if_neg nt,early z hi last]
    · exact ⟨hj,fun k hk eq => miss k hk ((f.twin h (by omega)).mpr eq),(f.twin h hj).mp hit⟩

end Alias29.U2752.OwnerMatched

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
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open TopSeek (loc)
open Tip (matched codeBase)
open TopHash (pairState pairWords PairReady)
open OwnerMatched (at_entry request)
open TopTwins (charge endWord)
variable {l : Layer} {s t u : MachineState} {n m : Nat} {h : Hash}

open Matched (restore restore_agree scanned_restore reply_new pair_call' scan_new charge_le')
open LogHeads (Agree)

/-- `Stored` reads memory, x4, x8, x16 and x26 only; it survives a change of x1 and x9. -/
theorem stored_agree {r t : MachineState} {a : BitVec 256} {tw : Option Nat}
    (st : LogHeap.Logical.Stored s r a n m tw) (A : Agree r t) : LogHeap.Logical.Stored s t a n m tw := by
  have e4 := A.regs .x4 (by decide) (by decide)
  have m' (z : Word) := A.getMem z
  have st4 := st.x4
  refine ⟨fun x hx => ?_,?_,?_,?_,?_,?_,st.twinLt,fun i e => ?_,fun z lo nx gap tw' => ?_,?_⟩
  · have h1 : x ≠ .x1 := fun e => hx (e ▸ List.mem_cons_self)
    have h9 : x ≠ .x9 := fun e => hx (e ▸ by decide)
    exact (A.regs x h1 h9).trans (st.regs x hx)
  · rw [A.regs .x26 (by decide) (by decide)]; exact st.veto
  · unfold TopHash.start; rw [e4,m']; exact st.startEq
  · unfold TopHash.slot; rw [e4,m']; exact st.endEq
  · obtain ⟨lo,hi,lf,rt,lb⟩ := st.record
    exact ⟨(m' _).trans lo,(m' _).trans hi,by rw [m']; exact lf,by rw [m']; exact rt,by rw [m']; exact lb⟩
  · rw [m']; exact st.newFlag
  · rw [m']; exact st.twin i e
  · rw [m']; exact st.keepAway z lo nx gap tw'
  · rw [m']; exact st.tree

/-- The nonroot match on the installed image with the sharper exit. -/
theorem nonroot_paid (h : Hash) (pc : s.pc = loc (seekPC l) (matched l))
    (pair : PairReady s) (table : HT3.Matched.Table s n m)
    (deep : TopHash.parent s ≠ s.getReg .x6) (low : 0x2060 ≤ (s.getReg .x4).toNat) :
    ∃ t k tw, Prefix image h (stop l) s t k ∧ TracePrefix h (stop l) s t k [request s] ∧
      k ≤ 7*n+55 ∧ FixedSegment image h (Eq t) s (request s).blocks (7*n+72) ∧
       LogHeap.Logical.Stored s t (h (request s)) n m tw ∧
      LogHeap.Logical.TwinSpec s (h (request s)) n tw ∧
      ∃ r, OwnerMatched.Inserted (seekPC l) (matched l) s r (h (request s)) n m ∧ Agree r t := by
  obtain ⟨p,q,paid⟩ := Matched.pair_call_paid h pc pair
  obtain ⟨v,u,reply,quiet,upc,f,r,A⟩ := reply_new pc pair table deep (h (request s))
  obtain ⟨x,y⟩ := quiet.sound h
  obtain ⟨t,k,last,trace,bound,scan,done⟩ := Matched.scan_new_paid h upc (layout_agree A f.layout)
  obtain ⟨tw,st,spec,ins⟩ := OwnerMatched.insert_sharp table f r (scanned_restore A done) low
  refine ⟨t,_,tw,(p.trans x).trans last,(q.trans y).trans trace,?_,
    Matched.fixed_tail paid (reply.trans scan) (by have := charge_le' (u.getReg .x7); omega),
    stored_agree st (restore_agree v t),spec,_,ins,restore_agree v t⟩
  have := charge_le' (u.getReg .x7)
  omega

#print axioms nonroot_paid

theorem nonroot_stored (h : Hash) (pc : s.pc = loc (seekPC l) (matched l))
    (pair : PairReady s) (table : HT3.Matched.Table s n m)
    (deep : TopHash.parent s ≠ s.getReg .x6) (low : 0x2060 ≤ (s.getReg .x4).toNat) :
    ∃ t k tw, Prefix image h (stop l) s t k ∧ TracePrefix h (stop l) s t k [request s] ∧
      k ≤ 7*n+55 ∧ LogHeap.Logical.Stored s t (h (request s)) n m tw ∧
      LogHeap.Logical.TwinSpec s (h (request s)) n tw ∧
      ∃ r, OwnerMatched.Inserted (seekPC l) (matched l) s r (h (request s)) n m ∧ Agree r t := by
  obtain ⟨t,k,tw,p,q,b,_,r⟩ := nonroot_paid h pc pair table deep low
  exact ⟨t,k,tw,p,q,b,r⟩

end Alias29.U2752.SignerLog.Scan.PathWindow

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose w count addr base addr_nat seekPC)
open TopSeek (Span loc)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {l : Layer} {I : Inputs} {H : Heap} {s : MachineState} {li ri : ℕ}

/-- The active frame lies above the reply area. -/
theorem MatchAt.low_frame (a : MatchAt l I H s li ri) : 0x2060 ≤ (s.getReg .x4).toNat := by
  have hj := a.here.active.2
  rw [a.here.frame,addr_lt (l := l) hj]
  omega

/-- Below the root children the parent frame is not the root frame. -/
theorem MatchAt.deep_parent (a : MatchAt l I H s li ri) (d4 : 4 ≤ H.active) :
    TopHash.parent s ≠ s.getReg .x6 := by
  rw [a.here.parent,a.here.real.regs.root]
  intro e
  have hj := a.here.active.2
  have := congrArg BitVec.toNat e
  rw [addr_lt (l := l) (by omega)] at this
  change _ = 0x92040 at this
  omega

/-- Phase rule 5 (nonroot), end to end: one run from the matched word of a join `a ≥ 4` makes the
single call `pairQuery l I H li ri`, takes at most `7n+55` steps, and reaches the resume word
realizing `H.matched` with the first twin. -/
theorem MatchAt.run_frame (a : MatchAt l I H s li ri) (d4 : 4 ≤ H.active) (h : Hash) :
    ∃ t k tw, Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k [pairQuery l I H li ri] ∧
      Traverse.StepFrame h s t [pairQuery l I H li ri] (7 * H.top.recs.length + 72) ∧ k ≤ 7 * H.top.recs.length + 55 ∧
      tw = firstTwin H.top.recs ((h (pairQuery l I H li ri)).extractLsb' 0 64)
        (TopHash.high (h (pairQuery l I H li ri))) ∧
      AtResume l I (H.matched l li ri (h (pairQuery l I H li ri)) tw) t H.top.recs.length := by
  obtain ⟨t,k,tw,pre,trace,cost,paid,st,spec,r,ins,A⟩ :=
    SignerLog.Scan.PathWindow.nonroot_paid (l := l) h a.pc a.ready a.table (a.deep_parent d4) (a.low_frame)
  have rq := a.request
  rw [rq] at trace paid st spec ins
  have x7 : s.getReg .x7 = 0 := a.here.real.regs.batch
  have pc : t.pc = loc (seekPC l) 18 := by
    rw [A.pc,ins.pc,x7]; rfl
  have x16 : t.getReg .x16 = TopHash.slot s + 32 := by
    rw [A.regs .x16 (by decide) (by decide),ins.cursor,x7,if_pos rfl]
  have x8 : t.getReg .x8 = TopHash.slot s :=
    (A.regs .x8 (by decide) (by decide)).trans ins.slotReg
  obtain ⟨e,res⟩ := a.resume d4 st spec pc x8 x16
  exact ⟨t,k,tw,pre,trace,Traverse.StepFrame.of_run (a.headFrame st) (a.searchMemory st) (by simpa [Traverse.queryBlocks] using paid),cost,e,res⟩

#print axioms MatchAt.run_frame

theorem MatchAt.run_head (a : MatchAt l I H s li ri) (d4 : 4 ≤ H.active) (h : Hash) :
    ∃ t k tw, Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k [pairQuery l I H li ri] ∧
      HeadFrame s t ∧ k ≤ 7 * H.top.recs.length + 55 ∧
      tw = firstTwin H.top.recs ((h (pairQuery l I H li ri)).extractLsb' 0 64)
        (TopHash.high (h (pairQuery l I H li ri))) ∧
      AtResume l I (H.matched l li ri (h (pairQuery l I H li ri)) tw) t H.top.recs.length := by
  obtain ⟨t,k,tw,p,q,f,r⟩ := a.run_frame d4 h
  exact ⟨t,k,tw,p,q,f.1,r⟩

theorem MatchAt.run (a : MatchAt l I H s li ri) (d4 : 4 ≤ H.active) (h : Hash) :
    ∃ t k tw, Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k [pairQuery l I H li ri] ∧
      k ≤ 7 * H.top.recs.length + 55 ∧
      tw = firstTwin H.top.recs ((h (pairQuery l I H li ri)).extractLsb' 0 64)
        (TopHash.high (h (pairQuery l I H li ri))) ∧
      AtResume l I (H.matched l li ri (h (pairQuery l I H li ri)) tw) t H.top.recs.length := by
  obtain ⟨t,k,tw,pre,tr,_,rest⟩ := a.run_head d4 h
  exact ⟨t,k,tw,pre,tr,rest⟩

#print axioms MatchAt.run_head
#print axioms MatchAt.run

end Alias29.U2752.LogHeap.Logical

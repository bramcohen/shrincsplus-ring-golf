import SignLogMatchedRoot2752
import SignLogHeapRuleMatchRun2752

/-!
Phase rules 5 and 6 at a root child, end to end (cost plan H7c, depth one).

`Logical.MatchAt.run_root`: from `MatchAt` at a root child (`a = 2, 3`), one run of the matched
word on the installed image makes the single call `pairQuery l I H li ri`, takes at most
`10·b + 59` steps with `b` the number of records in the label bucket, and reaches the resume word
realizing `H.appended l li ri v` (`AtResume`), with `v` the reply.

The machine run is `SignerLog.Scan.PathWindow.Matched.root_new`; its layout inputs (the parent
is the root, the bucket chain from the head cell, every cell and record above the reply area and
apart from the new slot, the terminal cell outside the active frame's first dword) are derived
here from `Realizes`. The realization is `Appended.realizes` of `SignLogHeapRuleAppend2752`.

Hypotheses beyond `MatchAt` and `a = 2 ∨ a = 3`, both about the bucket of the reply's label:
* `few`: it has fewer than 256 records (the helper's link budget);
* `fresh`: no record in it has both limbs equal to the reply's.
Jointly satisfiable: they hold whenever the bucket is empty, e.g. at the first record of a root
child. When `fresh` fails the helper takes its miss exit instead, a separate case.
-/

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
set_option maxHeartbeats 3000000

variable {l : Layer} {I : Inputs} {H : Heap} {s : MachineState} {li ri : ℕ}

/-- Phase rules 5 and 6 at a root child, end to end. -/
theorem MatchAt.run_root_frame (a : MatchAt l I H s li ri) (one : H.active = 2 ∨ H.active = 3) (h : Hash)
    (few : (tagIdx H.top (H.label l (h (pairQuery l I H li ri)))).length < 256)
    (fresh : ∀ k, k < H.top.recs.length →
      (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).tag = BitVec.ofNat 32 (H.label l (h (pairQuery l I H li ri))) →
      (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).lo ≠ (h (pairQuery l I H li ri)).extractLsb' 0 64 ∨
      (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).hi ≠ TopHash.high (h (pairQuery l I H li ri))) :
    ∃ t k, Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k [pairQuery l I H li ri] ∧
      Traverse.StepFrame h s t [pairQuery l I H li ri]
        (10 * (tagIdx H.top (H.label l (h (pairQuery l I H li ri)))).length + 76) ∧ k ≤ 10 * (tagIdx H.top (H.label l (h (pairQuery l I H li ri)))).length + 59 ∧
      AtResume l I (H.appended l li ri (h (pairQuery l I H li ri))) t H.top.recs.length := by
  have rq := a.request
  let v := h (pairQuery l I H li ri)
  have hv : @Eq (BitVec 256) (h (OwnerMatched.request s)) (h (pairQuery l I H li ri)) := by rw [rq]
  have hA := a.here.active.2
  have cl := LowerFrames.count_le l
  have two := a.two
  have room := a.room
  have fit := lists_fit hA
  have al := lists_align (l := l) (j := H.active) (by omega)
  have lowA := lists_ge_frames (l := l) (j := H.active) (by omega)
  have half : H.active / 2 = 1 := by rcases one with e|e <;> rw [e]
  have mr := modulus_root l
  have lab : H.label l v < 128 := by
    unfold Heap.label; rw [half]
    have := Nat.mod_lt (v.toNat % 2^120) mr.1
    omega
  have slotN := a.slotN
  have x4N : (s.getReg .x4).toNat = 0x92000 + 64 * H.active := by
    rw [a.here.frame]; exact addr_lt hA
  -- the parent is the root
  have near : TopHash.parent s = s.getReg .x6 := by
    rw [a.here.parent,half,a.here.real.regs.root]
    apply BitVec.eq_of_toNat_eq
    rw [addr_lt (l := l) (by omega)]; rfl
  -- the bucket chain from the head cell
  obtain ⟨d,chain⟩ := a.here.real.chains H.active one (H.label l v) lab
  have ptr : LogHeads.Append.pointer s (s.getReg .x4 + 8) = LogHeap.heads l H.active := by
    unfold LogHeads.Append.pointer
    rw [a.here.frame,(a.here.real.static _ (by omega) hA).limit]
    refine ze_trunc _ ?_
    rw [limit_nat hA]; omega
  have cellEq : LogHeads.Append.pointer s (s.getReg .x4 + 8) +
      BitVec.ofNat 64 (4 * (v.toNat % 2^120 % LogHeap.modulus l (H.active / 2))) =
      cell l H.active (H.label l v) := by
    rw [ptr]; rfl
  have cN := cell_nat' (l := l) hA lab
  have alN (q : Word) : (alignToDword q).toNat = q.toNat - q.toNat % 8 := alignToDword_toNat q
  have recN (k : ℕ) (hk : k < H.top.recs.length) (off : Word) (ho : off.toNat < 32) :
      (recAddr l H.active k + off).toNat = (lists l H.active).toNat + 32 * k + off.toNat := by
    exact rec_off hA (lt_trans hk room) ho
  have memT {p : Word} (m : p ∈ tagged l H.top H.active (H.label l v)) :
      ∃ k, k < H.top.recs.length ∧
        (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).tag = BitVec.ofNat 32 (H.label l v) ∧
        p = recAddr l H.active k := tagged_mem' m
  have cells : SignerLog.Scan.PathWindow.Matched.Far s (alignToDword (LogHeads.Append.pointer s (s.getReg .x4 + 8) +
      BitVec.ofNat 64 (4 * ((h (OwnerMatched.request s)).toNat % 2^120 %
        LogHeap.modulus l (H.active / 2))))) ∧
      ∀ p ∈ tagged l H.top H.active (H.label l v), SignerLog.Scan.PathWindow.Matched.Far s (alignToDword (p + 28)) := by
    refine ⟨?_,fun p m => ?_⟩
    · rw [hv,cellEq]
      unfold SignerLog.Scan.PathWindow.Matched.Far
      rw [alN,cN,slotN]
      omega
    · obtain ⟨k,hk,_,rfl⟩ := memT m
      have r28 := recN k hk 28 (by decide)
      simp only [show (28 : Word).toNat = 28 from rfl] at r28
      unfold SignerLog.Scan.PathWindow.Matched.Far
      rw [alN,r28,slotN]
      omega
  have nodes : ∀ p ∈ tagged l H.top H.active (H.label l v), SignerLog.Scan.PathWindow.Matched.Far s p ∧ SignerLog.Scan.PathWindow.Matched.Far s (p + 8) ∧
      (s.getMem p ≠ (h (OwnerMatched.request s)).extractLsb' 0 64 ∨
        s.getMem (p + 8) ≠ TopHash.high (h (OwnerMatched.request s))) := by
    intro p m
    obtain ⟨k,hk,tag,rfl⟩ := memT m
    have r0 : (recAddr l H.active k).toNat = (lists l H.active).toNat + 32 * k :=
      rec_nat hA (by omega)
    have r8 := recN k hk 8 (by decide)
    simp only [show (8 : Word).toNat = 8 from rfl] at r8
    have hk' : k < (H.frame H.active).recs.length := hk
    have rc := a.here.real.recs H.active two hA k hk'
    have glo : (H.top.recs.getD k ⟨0,0,0,0,0,0⟩) = (H.frame H.active).recs.get ⟨k,hk'⟩ := by
      simp [Heap.top, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
    refine ⟨?_,?_,?_⟩
    · unfold SignerLog.Scan.PathWindow.Matched.Far; rw [r0,slotN]; omega
    · unfold SignerLog.Scan.PathWindow.Matched.Far; rw [r8,slotN]; omega
    · rw [hv,rc.lo,rc.hi,← glo]
      exact fresh k hk tag
  have dsep : alignToDword d ≠ s.getReg .x4 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [alN,x4N] at this
    rcases Chain.last_eq chain with ⟨_,q⟩|⟨p,lp,q⟩
    · rw [q,cN] at this; omega
    · have m := List.mem_of_getLast? lp
      obtain ⟨k,hk,_,rfl⟩ := memT m
      have r28 := recN k hk 28 (by decide)
      simp only [show (28 : Word).toNat = 28 from rfl] at r28
      rw [q,r28] at this
      omega
  have chain' : LogHeads.Append.Chain s (LogHeads.Append.pointer s (s.getReg .x4 + 8) +
      BitVec.ofNat 64 (4 * ((h (OwnerMatched.request s)).toNat % 2^120 %
        LogHeap.modulus l (H.active / 2)))) (tagged l H.top H.active (H.label l v)) d := by
    rw [hv,cellEq]; exact chain
  have few' : (tagged l H.top H.active (H.label l v)).length < 256 := by
    rw [tagged_eq,List.length_map]; exact few
  obtain ⟨t,k,u,pre,trace,cost,paid,tpc,tx8,tx16,st,regs,mem⟩ :=
    SignerLog.Scan.PathWindow.Matched.root_paid (l := l) h a.pc a.ready a.table near a.low_frame
      chain' cells nodes few' dsep
  rw [rq] at trace paid
  rw [hv] at st
  have e : Appended l I H s u t li ri v d :=
    ⟨a,one,st,regs,by rw [mem,a.here.slot two],chain⟩
  have x7 : s.getReg .x7 = 0 := a.here.real.regs.batch
  have hf : HeadFrame s t := by
    refine (a.headFrame e.st).trans ?_
    intro q _ hi al
    have base := lists_low hA.le
    have lower := e.lay.dlo
    exact e.kd' al (.inl (by omega))
  have sm : Traverse.SearchMemory s t := by
    intro z hz
    refine (kd e.out ?_).trans (a.searchMemory e.st z hz)
    intro eq
    have ne := congrArg BitVec.toNat eq
    rw [alignToDword_toNat] at ne
    have lower := e.lay.dlo
    have upper := e.lay.dhi
    have cap := e.lay.cap
    have base := lists_low hA.le
    have bank := Traverse.list_bank (l := l) (j := H.active + 1) hA
    rw [list_step hA] at bank
    omega
  rw [tagged_eq,List.length_map] at paid
  refine ⟨t,k,pre,trace,Traverse.StepFrame.of_run hf sm
    (by simpa [Traverse.queryBlocks] using paid),?_,⟨e.realizes,?_,⟨two,hA⟩,?_,?_,?_⟩⟩
  · rw [tagged_eq,List.length_map] at cost; exact cost
  · rw [tpc,x7]; rfl
  · exact ((regs .x4 (by decide)).trans st.x4).trans a.here.frame
  · rw [tx8,a.here.slot two]; rfl
  · rw [tx16,x7,if_pos rfl,a.here.slot two]; rfl

#print axioms MatchAt.run_root_frame

theorem MatchAt.run_root_head (a : MatchAt l I H s li ri) (one : H.active = 2 ∨ H.active = 3) (h : Hash)
    (few : (tagIdx H.top (H.label l (h (pairQuery l I H li ri)))).length < 256)
    (fresh : ∀ k, k < H.top.recs.length →
      (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).tag = BitVec.ofNat 32 (H.label l (h (pairQuery l I H li ri))) →
      (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).lo ≠ (h (pairQuery l I H li ri)).extractLsb' 0 64 ∨
      (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).hi ≠ TopHash.high (h (pairQuery l I H li ri))) :
    ∃ t k, Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k [pairQuery l I H li ri] ∧
      HeadFrame s t ∧ k ≤ 10 * (tagIdx H.top (H.label l (h (pairQuery l I H li ri)))).length + 59 ∧
      AtResume l I (H.appended l li ri (h (pairQuery l I H li ri))) t H.top.recs.length := by
  obtain ⟨t,k,p,q,f,r⟩ := a.run_root_frame one h few fresh
  exact ⟨t,k,p,q,f.1,r⟩

theorem MatchAt.run_root (a : MatchAt l I H s li ri) (one : H.active = 2 ∨ H.active = 3) (h : Hash)
    (few : (tagIdx H.top (H.label l (h (pairQuery l I H li ri)))).length < 256)
    (fresh : ∀ k, k < H.top.recs.length →
      (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).tag = BitVec.ofNat 32 (H.label l (h (pairQuery l I H li ri))) →
      (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).lo ≠ (h (pairQuery l I H li ri)).extractLsb' 0 64 ∨
      (H.top.recs.getD k ⟨0,0,0,0,0,0⟩).hi ≠ TopHash.high (h (pairQuery l I H li ri))) :
    ∃ t k, Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k [pairQuery l I H li ri] ∧
      k ≤ 10 * (tagIdx H.top (H.label l (h (pairQuery l I H li ri)))).length + 59 ∧
      AtResume l I (H.appended l li ri (h (pairQuery l I H li ri))) t H.top.recs.length := by
  obtain ⟨t,k,pre,tr,_,rest⟩ := a.run_root_head one h few fresh
  exact ⟨t,k,pre,tr,rest⟩

#print axioms MatchAt.run_root_head
#print axioms MatchAt.run_root

end Alias29.U2752.LogHeap.Logical

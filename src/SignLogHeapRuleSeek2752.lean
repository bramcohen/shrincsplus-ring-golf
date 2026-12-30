import SignLogHeapWitness2752
import SignLogHeapRange2752
import SignLogHeadSeek2752
import SignLogHeadCalls2752
import SignLogSegments2752

/-!
Phase rule 1 of the paid traversal: the seek dispatch
(`docs/reduction/SignLogAtRequestTraversal2752.md`, "Transition proof and termination", item 1).

From `AtSeek l I H s` the code reads only the active frame's END, LIMIT, LEFT, STEP and CUR.
These are fields of `H`, so the branch taken is a function of `H` (`seekCase`):

* `full`: a nonroot frame with no room jumps through the Full word to Miss.
* `tip`: a tip frame with room continues at the tip (seek word 65).
* `row`: a join with a saved cursor resumes its partner row (seek word 24).
* `descend`: a join with no saved cursor moves x4 to the supplier, the child picked by the low bit
  of STEP, and seeks again. The supplier is `2j + STEP mod 2`, so the successor heap
  `H.descend` is again a function of `H`.

Each case is a straight-line ordinary segment. It is returned as `Plain l s t k`, meaning `Steps`
on `SignerLog.image` together with `Quiet` for the stop of `l`, with an exact step count of at most
22. Memory and the kept registers are unchanged, so `Realizes l I H` carries over, and in the
`descend` case `AtSeek l I H.descend`. There are no hypotheses beyond `AtSeek`.
-/

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose w count addr base addr_nat seekPC)
open SignerLog.Scan.PathWindow (slice slice_at)
open SignerLog.Scan.PathWindow (slice_run Quiet)
open TopSeek (Span Kept Children loc word_eq_getWord32)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

/-- A straight-line ordinary segment on the log image that avoids the stop of `l`. -/
structure Plain (l : Layer) (s t : MachineState) (k : ℕ) : Prop where
  steps : Steps SignerLog.image s k k t
  quiet : Quiet SignerLog.image (SignerLog.Scan.TargetStages.stop l) s t k

/-- The four outcomes of the seek dispatch. -/
inductive SeekCase where
  | full
  | tip
  | row
  | descend
  deriving DecidableEq

/-- The active frame. -/
def Heap.top (H : Heap) : Frame := H.frame H.active

/-- The supplier of the active join: the child picked by the low bit of STEP. -/
def Heap.supplier (H : Heap) : ℕ := 2 * H.active + H.top.step % 2

/-- The heap after a descent to the supplier. -/
def Heap.descend (H : Heap) : Heap := { H with active := H.supplier }

/-- The branch the seek dispatch takes, as a function of the logical heap. -/
def seekCase (l : Layer) (H : Heap) : SeekCase :=
  if H.active = 1 then (if H.top.cur ≠ 0 then .row else .descend)
  else if capacity l H.active ≤ H.top.recs.length then .full
  else if count l / 2 ≤ H.active then .tip
  else if H.top.cur ≠ 0 then .row
  else .descend

/-- Where each case of the dispatch ends. -/
def SeekEnd (l : Layer) (I : Inputs) (H : Heap) (t : MachineState) : SeekCase → Prop
  | .full => Realizes l I H t ∧ t.pc = LogHeads.missPC l
  | .tip => Realizes l I H t ∧ t.pc = loc (seekPC l) 65 ∧ t.getReg .x4 = addr H.active
  | .row => Realizes l I H t ∧ t.pc = loc (seekPC l) 24 ∧ t.getReg .x4 = addr H.active
  | .descend => AtSeek l I H.descend t

variable {l : Layer} {I : Inputs} {H : Heap} {s t u : MachineState} {j k m : ℕ}

/-- The aligned gap after the frame array and before the first record array.
See SignLogHeadFrame2752 §1. -/
def HeadFrame (s t : MachineState) : Prop :=
  ∀ q : Word, 0xb1000 ≤ q.toNat → q.toNat + 8 ≤ 0xc0000 →
    q.toNat % 8 = 0 → t.getMem q = s.getMem q

theorem HeadFrame.of_mem (e : t.mem = s.mem) : HeadFrame s t := by
  intro q _ _ _
  simp only [MachineState.getMem,e]

theorem HeadFrame.trans (a : HeadFrame s t) (b : HeadFrame t u) : HeadFrame s u :=
  fun q lo hi al => (b q lo hi al).trans (a q lo hi al)

theorem HeadFrame.saved (p : HeadFrame s t) :
    t.getMem 0xb2000 = s.getMem 0xb2000 ∧
    t.getMem 0xb2008 = s.getMem 0xb2008 ∧
    t.getMem 0xb2010 = s.getMem 0xb2010 :=
  ⟨p 0xb2000 (by decide) (by decide) (by decide),p 0xb2008 (by decide) (by decide) (by decide),
    p 0xb2010 (by decide) (by decide) (by decide)⟩

#print axioms HeadFrame.of_mem
#print axioms HeadFrame.trans
#print axioms HeadFrame.saved

theorem Quiet.trans' {cut : MachineState → Prop} (a : Quiet SignerLog.image cut s t k)
    (b : Quiet SignerLog.image cut t u m) : Quiet SignerLog.image cut s u (k+m) := by
  induction a with
  | refl => rw [Nat.zero_add]; exact b
  | step go op step _ ih => rw [Nat.add_right_comm]; exact .step go op step (ih b)

theorem Plain.trans (a : Plain l s t k) (b : Plain l t u m) : Plain l s u (k+m) :=
  ⟨a.steps.trans b.steps,Quiet.trans' a.quiet b.quiet⟩

/-- The seek block avoids every stop pc. -/
theorem seek_plain (run : Steps (LogHeap.Seek.block l) s k k t) : Plain l s t k := by
  have clear : ∀ a : MachineState, (seekPC l).toNat ≤ a.pc.toNat →
      a.pc.toNat < (seekPC l).toNat + 4 * (LogHeap.Seek.words l).length →
      ¬ SignerLog.Scan.TargetStages.stop l a := by
    intro a lo hi
    have band := And.intro lo hi
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  have r := slice_run (LogHeap.Seek.installed l) clear run
  exact ⟨r.1,r.2⟩

/-- The Full word avoids every stop pc. -/
theorem full_plain (pc : s.pc = LogHeads.fullPC l) : Plain l s (s.setPC (LogHeads.missPC l)) 1 := by
  have here : CodeAt (slice (LogHeads.fullPC l) [0x22c0006f]) (LogHeads.fullPC l) [0x22c0006f] :=
    slice_at (by cases l <;> decide) (by cases l <;> decide) (by cases l <;> decide)
  have site : CodeAt SignerLog.image (LogHeads.fullPC l) [0x22c0006f] := by
    cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have run : Steps (slice (LogHeads.fullPC l) [0x22c0006f]) s 1 1 (s.setPC (LogHeads.missPC l)) := by
    refine LogHeads.Append.one (m := .jal .x0 0x22c)
      (CodeAt.fetch_at here 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)) rfl rfl ?_
    rw [Micro.exec,pc]
    cases l <;> rfl
  have clear : ∀ a : MachineState, (LogHeads.fullPC l).toNat ≤ a.pc.toNat →
      a.pc.toNat < (LogHeads.fullPC l).toNat + 4 * [(0x22c0006f : BitVec 32)].length →
      ¬ SignerLog.Scan.TargetStages.stop l a := by
    intro a lo hi
    have band := And.intro lo hi
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  have r := slice_run site clear run
  exact ⟨r.1,r.2⟩

theorem addr_lt (hj : j < count l) : (addr j).toNat = 0x92000 + 64 * j := by
  have := LowerFrames.count_le l
  rw [addr_nat (by omega)]; rfl

theorem addr_span (hj : j < count l) : Span (addr j) 64 := by
  have := LowerFrames.count_le l
  refine ⟨?_,?_⟩ <;> rw [addr_lt hj] <;> (try unfold MEMORY_BYTES) <;> omega

/-- A 32-bit field read through x4. -/
theorem field_at (x4 : s.getReg .x4 = addr j) (hj : j < count l) (off : ℕ) :
    TopSeek.field s off = (s.getWord32 (addr j + BitVec.ofNat 64 off)).zeroExtend 64 := by
  rw [TopSeek.field,x4,word_eq_getWord32 (addr_span hj).1]

theorem ze_trunc (v : Word) (h : v.toNat < 2^32) : (v.truncate 32).zeroExtend 64 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth]
  omega

/-- `Realizes` reads only the frames and the veto bit, so it moves with the active index. -/
theorem Realizes.descend (r : Realizes l I H s) : Realizes l I H.descend s :=
  ⟨r.static,r.finish,r.step,r.cur,r.room,r.root,r.recs,r.chains,r.triples,r.tree,
    ⟨r.regs.state,r.regs.control,r.regs.mode,r.regs.root,r.regs.batch,r.regs.packet,
      r.regs.size,r.regs.output,r.regs.veto,r.regs.radix⟩⟩

theorem keeps_pc (s : MachineState) (p : Word) : Keeps s (s.setPC p) := fun _ _ => rfl

/-- A realization with x4 at the active frame, at any pc. -/
structure Here (l : Layer) (I : Inputs) (H : Heap) (s : MachineState) : Prop where
  real : Realizes l I H s
  active : 1 ≤ H.active ∧ H.active < count l
  frame : s.getReg .x4 = addr H.active

theorem AtSeek.here (a : AtSeek l I H s) : Here l I H s := ⟨a.real,a.active,a.frame⟩

theorem keeps_kept (k : Kept s t) : Keeps s t := keeps_of k.regs (by decide)

theorem Here.kept (a : Here l I H s) (k : Kept s t) (x4 : t.getReg .x4 = s.getReg .x4) :
    Here l I H t :=
  ⟨a.real.congr k.mem (keeps_kept k),a.active,x4.trans a.frame⟩

theorem Here.span (a : Here l I H s) : Span (s.getReg .x4) 64 := by
  rw [a.frame]; exact addr_span a.active.2

private theorem lists_room (hj : j < count l) :
    (lists l j).toNat + 72 * capacity l j ≤ 0xfcf000 := by
  rw [← list_step hj]
  exact (list_span (show j+1 ≤ count l by omega)).2.1

theorem rec_nat {n : ℕ} (hj : j < count l) (hn : n ≤ capacity l j) :
    (recAddr l j n).toNat = (lists l j).toNat + 32 * n := by
  have := lists_room hj
  rw [recAddr,BitVec.toNat_add,w,BitVec.toNat_ofNat]
  omega

theorem limit_nat (hj : j < count l) :
    (LogHeap.limit l j (lists l j)).toNat = (lists l j).toNat + 32 * capacity l j := by
  have := lists_room hj
  have c : capacity l j < 2^20 := by omega
  rw [LogHeap.limit,BitVec.toNat_add,BitVec.toNat_shiftLeft,w,BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show capacity l j < 2^64 by omega)]
  omega

theorem Here.root (a : Here l I H s) : TopSeek.root s = true ↔ H.active = 1 := by
  have e := addr_lt (l := l) a.active.2
  rw [TopSeek.root,a.frame,a.real.regs.root,beq_iff_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [e] at this
    change 0x92000 + 64 * H.active = 0x92040 at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [e,h]; rfl

theorem Here.field4 (a : Here l I H s) (two : 2 ≤ H.active) :
    (TopSeek.field s 4).toNat = (lists l H.active).toNat + 32 * H.top.recs.length := by
  have hj := a.active.2
  have room := a.real.room _ two hj
  rw [field_at a.frame hj,show addr H.active + BitVec.ofNat 64 4 = addr H.active + 4 from rfl,
    a.real.finish _ a.active.1 hj,ze_trunc _ (by have := lists_room hj; rw [rec_nat hj room]; omega),
    rec_nat hj room]
  rfl

theorem Here.field8 (a : Here l I H s) :
    (TopSeek.field s 8).toNat = (lists l H.active).toNat + 32 * capacity l H.active := by
  have hj := a.active.2
  rw [field_at a.frame hj,show addr H.active + BitVec.ofNat 64 8 = addr H.active + 8 from rfl,
    (a.real.static _ a.active.1 hj).limit,
    ze_trunc _ (by have := lists_room hj; rw [limit_nat hj]; omega),limit_nat hj]

theorem Here.full (a : Here l I H s) (two : 2 ≤ H.active) :
    TopSeek.full s = true ↔ capacity l H.active ≤ H.top.recs.length := by
  rw [TopSeek.full,Bool.not_eq_true',BitVec.ult,decide_eq_false_iff_not,a.field4 two,a.field8]
  omega

theorem Here.field16 (a : Here l I H s) :
    TopSeek.field s 16 =
      if H.active < count l / 2 then (w H.active <<< (7 : Nat)) + 0x92000 else 0 := by
  have hj := a.active.2
  have := LowerFrames.count_le l
  rw [field_at a.frame hj,show addr H.active + BitVec.ofNat 64 16 = addr H.active + 16 from rfl,
    (a.real.static _ a.active.1 hj).left]
  split_ifs with lt
  · apply ze_trunc
    rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,w,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (show H.active < 2^64 by omega)]
    change (H.active * 2^7 % 2^64 + 0x92000) % 2^64 < 2^32
    omega
  · rfl

theorem Here.tip (a : Here l I H s) : TopSeek.tip s = true ↔ count l / 2 ≤ H.active := by
  rw [TopSeek.tip,a.field16,beq_iff_eq]
  have := LowerFrames.count_le l
  split_ifs with lt
  · constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,w,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (show H.active < 2^64 by omega)] at this
      change (H.active * 2^7 % 2^64 + 0x92000) % 2^64 = 0 at this
      omega
    · intro h; omega
  · exact ⟨fun _ => by omega,fun _ => rfl⟩

theorem Here.field24 (a : Here l I H s) :
    TopSeek.field s 24 = (BitVec.ofNat 32 H.top.step).zeroExtend 64 := by
  have hj := a.active.2
  rw [field_at a.frame hj,show addr H.active + BitVec.ofNat 64 24 = addr H.active + 24 from rfl,
    a.real.step _ a.active.1 hj]
  rfl

theorem Here.field28 (a : Here l I H s) : TopSeek.field s 28 = H.top.cur.zeroExtend 64 := by
  have hj := a.active.2
  rw [field_at a.frame hj,show addr H.active + BitVec.ofNat 64 28 = addr H.active + 28 from rfl,
    a.real.cur _ a.active.1 hj]
  rfl

theorem Here.live (a : Here l I H s) : TopSeek.live s = true ↔ H.top.cur ≠ 0 := by
  rw [TopSeek.live,a.field28,bne_iff_ne,ne_eq,ne_eq]
  constructor
  · intro h e; apply h; rw [e]; rfl
  · intro h e
    apply h
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat e
    have lt := H.top.cur.isLt
    have z1 : (0 : BitVec 32).toNat = 0 := rfl
    have z2 : (0 : Word).toNat = 0 := rfl
    simp only [BitVec.zeroExtend,BitVec.toNat_setWidth] at this
    rw [z2] at this
    rw [z1]
    omega

theorem Here.batch (a : Here l I H s) : TopSeek.batch s = false := by
  rw [TopSeek.batch,a.real.regs.batch]; rfl

private theorem left_nat (a : ℕ) (ha : a < 1984) :
    ((w a <<< (7 : Nat)) + 0x92000 : Word).toNat = 598016 + 128 * a := by
  rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,w,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show a < 2^64 by omega)]
  change (a * 2^7 % 2^64 + 0x92000) % 2^64 = _
  omega

private theorem offset_nat (st : ℕ) :
    (TopSeek.offset ((BitVec.ofNat 32 st).zeroExtend 64)).toNat = 64 * (st % 2) := by
  have e : TopSeek.side ((BitVec.ofNat 32 st).zeroExtend 64) = BitVec.ofNat 64 (st % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [TopSeek.side,BitVec.toNat_and,BitVec.toNat_ofNat,show (1 : Word).toNat = 1 from rfl,
      Nat.and_one_is_mod]
    simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  rw [TopSeek.offset,e,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  omega

theorem Here.draw (a : Here l I H s) (inner : H.active < count l / 2) :
    TopSeek.draw s = addr H.supplier := by
  have := LowerFrames.count_le l
  have hs : H.supplier < count l := by unfold Heap.supplier; omega
  rw [TopSeek.draw,a.field16,if_pos inner,a.field24]
  apply BitVec.eq_of_toNat_eq
  rw [addr_lt hs,BitVec.toNat_add,left_nat _ (by omega),offset_nat]
  unfold Heap.supplier
  omega

/-- The exact step count of each case (all ordinary instructions, one cycle each). -/
def seekSteps (l : Layer) (H : Heap) : ℕ :=
  match seekCase l H with
  | .full => 5
  | .tip => 6
  | .row => (if H.active = 1 then 1 else 6) + 9
  | .descend => (if H.active = 1 then 1 else 6) + 12

theorem seekSteps_le (l : Layer) (H : Heap) : seekSteps l H ≤ 18 := by
  unfold seekSteps; split <;> (try split_ifs) <;> omega

theorem count_ge (l : Layer) : 4 ≤ count l := by cases l <;> decide

theorem full_site (l : Layer) :
    loc (seekPC l) (LowerSeek.fullIndex (seekPC l)) = LogHeads.fullPC l := by
  cases l <;> rfl

/-- Join entry: either the saved row (word 24) or the descent to the supplier. -/
private theorem join_case (a : Here l I H s) (pc : s.pc = loc (seekPC l) 6)
    (inner : H.active < count l / 2) :
    ∃ t, Plain l s t (if H.top.cur ≠ 0 then 9 else 12) ∧
      (if H.top.cur ≠ 0 then SeekEnd l I H t .row else SeekEnd l I H t .descend) := by
  obtain ⟨t,run,next,ch⟩ := (LogHeap.Seek.shared l).join pc a.span
  have pl := seek_plain run
  have kt := a.kept ch.toKept
  have bt := a.batch
  by_cases cur : H.top.cur ≠ 0
  · have lv : TopSeek.live s = true := a.live.2 cur
    simp only [TopSeek.joinCost,TopSeek.joinPC,lv,if_true] at pl next
    have fr : t.getReg .x4 = s.getReg .x4 := by
      rw [ch.frame,if_pos (by simp [lv])]
    simp only [if_pos cur]
    exact ⟨t,pl,(kt fr).real,next,fr.trans a.frame⟩
  · have lv : TopSeek.live s = false := by
      cases e : TopSeek.live s
      · rfl
      · exact absurd (a.live.1 e) cur
    simp only [TopSeek.joinCost,TopSeek.joinPC,lv,bt,Bool.false_eq_true,if_false]
      at pl next
    have fr : t.getReg .x4 = TopSeek.draw s := by
      rw [ch.frame,if_neg (by simp [lv,bt])]
    simp only [if_neg cur]
    have hs : H.supplier < count l := by unfold Heap.supplier; omega
    refine ⟨t,pl,⟨?_,?_,?_,?_⟩⟩
    · exact (a.real.congr ch.mem (keeps_kept ch.toKept)).descend
    · rw [next,loc,Nat.mul_zero,BitVec.add_zero]
    · have := a.active.1
      simp only [Heap.descend,Heap.supplier] at hs ⊢
      omega
    · rw [fr,a.draw inner]; rfl

/-- Phase rule 1: the seek dispatch. -/
theorem seek_rule (at0 : AtSeek l I H s) :
    ∃ t, Plain l s t (seekSteps l H) ∧ SeekEnd l I H t (seekCase l H) := by
  have a := at0.here
  have c4 := count_ge l
  obtain ⟨t,run,next,x4,kp⟩ := LogHeap.Seek.visit l at0.pc a.span
  have pl := seek_plain run
  have at1 := a.kept kp x4
  by_cases r : H.active = 1
  · have rt : TopSeek.root s = true := a.root.2 r
    have inner : H.active < count l / 2 := by omega
    simp only [TopSeek.seekCost,LowerSeek.seekPC,rt,if_true] at pl next
    obtain ⟨u,pu,eu⟩ := join_case at1 next inner
    have e1 : seekCase l H = if H.top.cur ≠ 0 then .row else .descend := by
      rw [seekCase,if_pos r]
    unfold seekSteps
    rw [e1]
    by_cases cur : H.top.cur ≠ 0
    · simp only [if_pos cur,if_pos r] at pu eu ⊢
      exact ⟨u,pl.trans pu,eu⟩
    · simp only [if_neg cur,if_pos r] at pu eu ⊢
      exact ⟨u,pl.trans pu,eu⟩
  have rt : TopSeek.root s = false := by
    cases e : TopSeek.root s
    · rfl
    · exact absurd (a.root.1 e) r
  have two : 2 ≤ H.active := by have := a.active.1; omega
  by_cases f : capacity l H.active ≤ H.top.recs.length
  · have ft : TopSeek.full s = true := (a.full two).2 f
    simp only [TopSeek.seekCost,LowerSeek.seekPC,rt,ft,Bool.false_eq_true,if_true,if_false]
      at pl next
    rw [full_site] at next
    have e1 : seekCase l H = .full := by rw [seekCase,if_neg r,if_pos f]
    unfold seekSteps
    rw [e1]
    refine ⟨_,pl.trans (full_plain next),?_,rfl⟩
    exact at1.real.congr rfl (keeps_pc _ _)
  have ft : TopSeek.full s = false := by
    cases e : TopSeek.full s
    · rfl
    · exact absurd ((a.full two).1 e) f
  by_cases tp : count l / 2 ≤ H.active
  · have tt : TopSeek.tip s = true := a.tip.2 tp
    simp only [TopSeek.seekCost,LowerSeek.seekPC,rt,ft,tt,Bool.false_eq_true,if_true,if_false]
      at pl next
    have e1 : seekCase l H = .tip := by rw [seekCase,if_neg r,if_neg f,if_pos tp]
    unfold seekSteps
    rw [e1]
    exact ⟨t,pl,at1.real,next,at1.frame⟩
  have tt : TopSeek.tip s = false := by
    cases e : TopSeek.tip s
    · rfl
    · exact absurd (a.tip.1 e) tp
  have inner : H.active < count l / 2 := by omega
  simp only [TopSeek.seekCost,LowerSeek.seekPC,rt,ft,tt,Bool.false_eq_true,if_false] at pl next
  obtain ⟨u,pu,eu⟩ := join_case at1 next inner
  have e1 : seekCase l H = if H.top.cur ≠ 0 then .row else .descend := by
    rw [seekCase,if_neg r,if_neg f,if_neg tp]
  unfold seekSteps
  rw [e1]
  by_cases cur : H.top.cur ≠ 0
  · simp only [if_pos cur,if_neg r] at pu eu ⊢
    exact ⟨u,pl.trans pu,eu⟩
  · simp only [if_neg cur,if_neg r] at pu eu ⊢
    exact ⟨u,pl.trans pu,eu⟩

end Alias29.U2752.LogHeap.Logical

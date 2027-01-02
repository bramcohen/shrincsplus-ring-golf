import SignLogHT3JoinOk2752
import TopReturn2752
import SignLogHT3WalkRunCont2752
import TopBatchDispatch2752
import SignLogHT3BatchTipEvent2752
import TopBatchTips2752

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open TopSeek (loc Kept)
variable {im : Image} {b rb ra : Word} {r s u : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem root_branch (tips : CodeAt im (loc b 65) TopHash.code) (pc : s.pc = loc b 65 + 136)
    (root : s.getReg .x4 = s.getReg .x6) :
    Steps im s 1 1 (s.setPC (loc b 65 + 648)) := by
  have op : fetch im s = some (.base (.BEQ .x4 .x6 512)) :=
    (CodeAt.fetch_at tips 34 _ rfl s pc).trans rfl
  have step : ordinaryStep s (.base (.BEQ .x4 .x6 512)) = some (s.setPC (loc b 65 + 648)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true, pc, root,
      beq_self_eq_true, BitVec.add_assoc]
    rfl
  exact .step op step (.refl _)

theorem fits_of_inList {t : MachineState} (shape : Shape r M) (heap : Heap r t c st cur)
    {k : Nat} (k2 : 2 ≤ k) (hk : k < 824) {p : Word} (h : InList t k p) : TopCall.Fits p := by
  obtain ⟨i, eq, rm⟩ := h
  have := shape.listAlign k k2 hk
  have := shape.listTop k k2 hk
  have := heap.start k (by omega) hk
  have := heap.finish k k2 hk
  have := heap.bound k k2 hk
  have mb : (0xff6000 : Nat) ≤ MEMORY_BYTES := by unfold MEMORY_BYTES; omega
  exact TopCall.fits_of_bounds (by omega) (by omega)

theorem inList_congr {s t : MachineState} {k : Nat} {p : Word} (mem : t.mem = s.mem)
    (h : InList s k p) : InList t k p := by
  have g (q : Word) : t.getMem q = s.getMem q := by simp only [MachineState.getMem, mem]
  obtain ⟨i, a, e⟩ := h
  exact ⟨i, by simp only [listStart, g]; exact a, by simp only [listStart, listEnd, g]; exact e⟩

structure RootOffer (b rb ra : Word) (r : MachineState) (M : Nat → Nat) (c st : Nat → Nat)
    (cur : Nat → Word) (s v : MachineState) : Prop where
  pc : v.pc = rb + 0x5c0
  mode : v.getReg .x7 = 0
  flag : v.getReg .x26 = s.getReg .x26
  saved : TopCall.Saved v ra
  left : InList v 2 (v.getReg .x17)
  right : InList v 3 (v.getReg .x18)
  fitsLeft : TopCall.Fits (v.getReg .x17)
  fitsRight : TopCall.Fits (v.getReg .x18)
  records : Records v
  heap : ∃ cur', Heap r v c st cur' ∧ JoinsOk r c st cur' ∧ ∀ j, 2 ≤ j → cur' j = cur j
  regs : ∀ i ∈ kept, v.getReg i = r.getReg i

theorem Exit.root_offer (seekCode : CodeAt im b TopSeek.code)
    (tips : CodeAt im (loc b 65) TopHash.code) (hb : loc b 65 + 648 = rb + 0x5c0)
    (ctrl : r.getReg .x3 = 0xb2000) (link : r.getMem 0xb2000 = ra) (free : ¬ Written r 0xb2000)
    {k : Nat} {i : Nat}
    (inv : Inv b r M (.resume k) s c st cur) (root : k / 2 = 1) (keep : Kept s u)
    (pc : u.pc = loc b 43) (at43 : MatchAt r u 1 (st 1) (i+1)) (hi : i < owed (st 1)) :
    ∃ v, Steps im u 6 6 v ∧ RootOffer b rb ra r M c st cur u v := by
  have rcv := inv.received k rfl
  have child : k = drawChild 1 (st 1) := by have e := rcv.child; rw [root] at e; exact e
  have count : c k = st 1 / 2 + 1 := by have e := rcv.count; rw [root] at e; exact e
  have ro : c (otherChild 1 (st 1)) = owed (st 1) := by have e := rcv.other; rw [root] at e; exact e
  have heap := inv.heap.congr keep.mem
  have shape := inv.shape
  have k2 : 2 ≤ k := inv.range.2.2 k rfl
  have d2 : 2 ≤ drawChild 1 (st 1) := by unfold drawChild; omega
  have d3 : drawChild 1 (st 1) < 824 := by unfold drawChild; omega
  have o2 : 2 ≤ otherChild 1 (st 1) := by unfold otherChild; omega
  have o3 : otherChild 1 (st 1) < 824 := by unfold otherChild; omega
  have dcap := heap.bound _ d2 d3
  have ocap := heap.bound _ o2 o3
  have olo := shape.listLo _ o2 o3
  have otop := shape.listTop _ o2 o3
  have rc : c (drawChild 1 (st 1)) = st 1 / 2 + 1 := by rw [← child]; exact count

  obtain ⟨t, run, tpc, w, x17, x18⟩ :=
    TopSeek.matched seekCode pc (by rw [at43.ptr]; exact frame_span (by omega))
  have ht := heap.after_cursor at43.ptr (by omega) (by omega) w
  have sa := stateAddr_frame (s := u) at43.ptr
  have rt : Records t := by
    apply Records.of_agree (inv.records.congr keep.mem) shape heap
    intro q' hq'
    exact w.keep q' (by rw [sa]; exact agree_write (by omega) hq')
  have tr (j : Reg) (hj : j ∉ TopSeek.scratch) : t.getReg j = u.getReg j := w.regs j hj
  have prev : (u.getReg .x16 - 32).toNat = listStart r (otherChild 1 (st 1)) + 32 * i := by
    rw [BitVec.toNat_sub, show (32 : Word).toNat = 32 from rfl, at43.cursor]
    have mb : listStart r (otherChild 1 (st 1)) + 32 * (i+1) < 2^64 := by omega
    omega
  have inDraw : InList t (drawChild 1 (st 1)) (u.getReg .x20) :=
    inList_of ht d2 d3 at43.drawn (by omega)
  have inOther : InList t (otherChild 1 (st 1)) (u.getReg .x16 - 32) :=
    inList_of ht o2 o3 prev (by omega)
  have sides : InList t 2 (t.getReg .x17) ∧ InList t 3 (t.getReg .x18) := by
    rw [x17, x18]
    rcases Nat.mod_two_eq_zero_or_one (st 1) with h | h
    · have z : (u.getReg .x14 != 0) = false := by
        have : u.getReg .x14 = 0 := by
          apply BitVec.eq_of_toNat_eq; rw [at43.side, h]; rfl
        rw [this]; rfl
      simp only [z, Bool.false_eq_true, if_false]
      have e1 : drawChild 1 (st 1) = 2 := by unfold drawChild; omega
      have e2 : otherChild 1 (st 1) = 3 := by unfold otherChild; omega
      rw [e1] at inDraw; rw [e2] at inOther
      exact ⟨inDraw, inOther⟩
    · have z : (u.getReg .x14 != 0) = true := by
        have : u.getReg .x14 ≠ 0 := by
          intro e; have := congrArg BitVec.toNat e; rw [at43.side, h] at this
          exact absurd this (by decide)
        simpa using this
      simp only [z, if_true]
      have e1 : drawChild 1 (st 1) = 3 := by unfold drawChild; omega
      have e2 : otherChild 1 (st 1) = 2 := by unfold otherChild; omega
      rw [e1] at inDraw; rw [e2] at inOther
      exact ⟨inOther, inDraw⟩

  have x6 : u.getReg .x6 = frame 1 :=
    ((keep.regs .x6 (by decide)).trans (inv.regs .x6 (by decide))).trans inv.rootReg
  have rootEq : t.getReg .x4 = t.getReg .x6 := by
    rw [w.frame, at43.ptr, tr .x6 (by decide), x6]
  have br := root_branch tips (by rw [tpc, loc_pair]) rootEq
  let v := t.setPC (loc b 65 + 648)
  have x3 : u.getReg .x3 = 0xb2000 :=
    ((keep.regs .x3 (by decide)).trans (inv.regs .x3 (by decide))).trans ctrl
  have ne : (0xb2000 : Word) ≠ TopSeek.stateAddr u := by
    rw [sa]; intro e; apply free; exact .inr (.inl ⟨1, le_rfl, by decide, .inr (by rw [e]; rfl)⟩)
  have um : u.getMem 0xb2000 = s.getMem 0xb2000 := by simp only [MachineState.getMem, keep.mem]
  have mlink : t.getMem 0xb2000 = ra := by
    rw [w.keep _ ne, um, inv.heap.outside _ free, link]
  have vm : v.mem = t.mem := by
    show (t.setPC (loc b 65 + 648)).mem = t.mem
    simp only [MachineState.setPC]
  have n3 : Reg.x3 ∉ TopSeek.scratch := by decide
  have n7 : Reg.x7 ∉ TopSeek.scratch := by decide
  have n26 : Reg.x26 ∉ TopSeek.scratch := by decide
  have f1 : TopCall.Fits (t.getReg .x17) := fits_of_inList shape ht le_rfl (by norm_num) sides.1
  have f2 : TopCall.Fits (t.getReg .x18) := fits_of_inList shape ht (by norm_num) (by norm_num) sides.2
  have g (q : Reg) : v.getReg q = t.getReg q := MachineState.getReg_setPC
  have m7 : v.getReg .x7 = 0 := by
    rw [g, tr .x7 n7, keep.regs .x7 n7]; exact inv.mode
  have m26 : v.getReg .x26 = u.getReg .x26 := by rw [g, tr .x26 n26]
  have sv : TopCall.Saved v ra :=
    ⟨by rw [g, tr .x3 n3, x3], by rw [MachineState.getMem_setPC]; exact mlink⟩
  have l2 : InList v 2 (v.getReg .x17) := by rw [g]; exact inList_congr vm sides.1
  have l3 : InList v 3 (v.getReg .x18) := by rw [g]; exact inList_congr vm sides.2
  have p1 : TopCall.Fits (v.getReg .x17) := by rw [g]; exact f1
  have p2 : TopCall.Fits (v.getReg .x18) := by rw [g]; exact f2
  have kr : ∀ i ∈ kept, v.getReg i = r.getReg i := fun i hi => by
    rw [g, tr i (kept_safe hi), keep.regs i (kept_safe hi)]; exact inv.regs i hi
  exact ⟨v, run.trans br, ⟨hb, m7, m26, sv, l2, l3, p1, p2, rt.congr vm,
    ⟨_, ht.congr vm, (inv.joinsOk (fun k' e => by cases e; exact root)).root _,
      fun j hj => Function.update_of_ne (by omega) _ _⟩, kr⟩⟩

theorem RootOffer.selected (ret : TopCall.Code im rb) {v : MachineState}
    (h : RootOffer b rb ra r M c st cur u v) (flag : u.getReg .x26 = 0) :
    ∃ t, Steps im v 10 10 t ∧ TopCall.Returned v t ra 1 (TopCall.pair v) := by
  have run := TopCall.Code.offer ret h.pc
  have done : ¬ (v.getReg .x7 = 0 ∧ v.getReg .x26 ≠ 0) := by
    rw [h.flag, flag]; simp
  have := TopCall.Code.accept ret h.pc done h.saved h.fitsLeft h.fitsRight
  rw [TopCall.offerCost, if_pos h.mode] at this
  exact this

theorem RootOffer.restart (ret : TopCall.Code im rb) {v : MachineState}
    (h : RootOffer b rb ra r M c st cur u v) (flag : u.getReg .x26 ≠ 0) :
    Steps im v 2 2 (v.setPC (rb + 0x4b4)) := by
  have run := TopCall.Code.offer ret h.pc
  rw [TopCall.offerCost, if_pos h.mode, TopCall.offerPC, if_pos ⟨h.mode, by rw [h.flag]; exact flag⟩]
    at run
  exact run
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open TopSeek (loc Kept)
variable {im : Image} {b rb ra : Word} {r s t v : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

structure Start (b : Word) (r : MachineState) (M : Nat → Nat) (c st : Nat → Nat)
    (cur : Nat → Word) (v : MachineState) : Prop where
  pc : v.pc = b
  mode : v.getReg .x7 = 1
  ptr : v.getReg .x4 = frame 823
  shape : Shape r M
  heap : ∃ cur', Heap r v c st cur' ∧ JoinsOk r c st cur' ∧ ∀ j, 2 ≤ j → cur' j = cur j
  records : Records v
  regs : ∀ i ∈ kept, v.getReg i = r.getReg i

theorem seek_loc (b : Word) : TopBatch.seek (loc b 159) = b := by
  simp only [TopBatch.seek, loc]; bv_omega

theorem x4_not_kept : Reg.x4 ∉ kept := by decide
theorem x7_not_kept : Reg.x7 ∉ kept := by decide

theorem start_of_transfer {u : MachineState} {cur₀ : Nat → Word} (x28 : r.getReg .x28 = frame 823)
    (shape : Shape r M) (heap : Heap r u c st cur) (jo : JoinsOk r c st cur)
    (ag : ∀ j, 2 ≤ j → cur j = cur₀ j) (rec : Records u)
    (regs : ∀ i ∈ kept, u.getReg i = r.getReg i)
    (pc : v.pc = b) (x4 : v.getReg .x4 = u.getReg .x28) (x7 : v.getReg .x7 = 1)
    (keep : RegsPreserved [.x4,.x7] u v) (mem : v.mem = u.mem) :
    Start b r M c st cur₀ v := by
  have kept_ne {i : Reg} (h : i ∈ kept) : i ∉ [Reg.x4, Reg.x7] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl)
    · exact x4_not_kept h
    · exact x7_not_kept h
  refine ⟨pc, x7, ?_, shape, ⟨cur, heap.congr mem, jo, ag⟩, rec.congr mem, ?_⟩
  · rw [x4, regs .x28 (by decide), x28]
  · intro i hi; rw [keep i (kept_ne hi)]; exact regs i hi

theorem start_of_full (batch : CodeAt im (loc b 159) TopBatch.code)
    (x28 : r.getReg .x28 = frame 823) {k : Nat}
    (inv : Inv b r M (.seek k) s c st cur) (keep : Kept s t) (pc : t.pc = loc b 159) :
    ∃ v, Steps im t 4 4 v ∧ Start b r M c st cur v := by
  have m7 : t.getReg .x7 = 0 := by rw [keep.regs .x7 (by decide)]; exact inv.mode
  obtain ⟨v, run, vpc, x4, x7, kp, mem⟩ := TopBatch.full batch pc m7
  refine ⟨v, run, start_of_transfer x28 inv.shape (inv.heap.congr keep.mem)
    (inv.joinsOk (fun _ e => by cases e)) (fun _ _ => rfl)
    (inv.records.congr keep.mem) ?_ (by rw [vpc, seek_loc]) x4 x7 kp mem⟩
  intro i hi; rw [keep.regs i (kept_safe hi)]; exact inv.regs i hi

theorem start_of_restart (batch : CodeAt im (loc b 159) TopBatch.code)
    (ret : TopCall.Code im rb) (hb : rb + 0x4b4 = loc b 159 + 4)
    (x28 : r.getReg .x28 = frame 823) (shape : Shape r M) {u : MachineState}
    (h : RootOffer b rb ra r M c st cur u t) (flag : u.getReg .x26 ≠ 0) :
    ∃ v, Steps im t 5 5 v ∧ Start b r M c st cur v := by
  have run := h.restart ret flag
  obtain ⟨cur', heap, jo, ag⟩ := h.heap
  let t' := t.setPC (rb + 0x4b4)
  have pc' : t'.pc = TopBatch.atPC (loc b 159) 1 := by
    show rb + 0x4b4 = _; rw [hb]; rfl
  obtain ⟨v, run2, vpc, x4, x7, kp, mem⟩ := TopBatch.restart batch pc'
  have g (q : Reg) : t'.getReg q = t.getReg q := MachineState.getReg_setPC
  have tm : t'.mem = t.mem := by show (t.setPC (rb + 0x4b4)).mem = t.mem; simp only [MachineState.setPC]
  refine ⟨v, run.trans run2, start_of_transfer x28 shape (heap.congr tm) jo ag (h.records.congr tm) ?_
    (by rw [vpc, seek_loc]) x4 x7 kp mem⟩
  intro i hi; rw [g]; exact h.regs i hi
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open TopSeek (loc Kept)
variable {im : Image} {b : Word} {r s t : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

def outStart (r : MachineState) (j : Nat) : Nat := listStart r j + 64 * cap j

structure Outs (r : MachineState) : Prop where
  out : ∀ j, 2 ≤ j → j < 824 → TopBatch.read r ((frame j).toNat + 48) = outStart r j
  used : ∀ j, 2 ≤ j → j < 824 → TopBatch.read r ((frame j).toNat + 52) = outStart r j
  stop : ∀ j, 2 ≤ j → j < 824 → TopBatch.read r ((frame j).toNat + 56) = outStart r j + 4 * cap j
  apart : ∀ j k, 2 ≤ j → j < k → k < 824 → listStart r j + 72 * cap j ≤ listStart r k
  top : ∀ j, 2 ≤ j → j < 824 → listStart r j + 72 * cap j ≤ 2^24

theorem frame_aligned {j : Nat} (hj : j < 824) : (frame j).toNat % 8 = 0 := by
  rw [frame_nat (by omega)]; omega

theorem read_frame (s : MachineState) {j : Nat} (hj : j < 824) (off : Nat) (ho : off < 64) :
    TopBatch.read s ((frame j).toNat + off) = (TopSeek.word s (frame j) off).toNat := by
  rw [TopSeek.word_eq_getWord32 (frame_aligned hj), toNat_zext32]
  unfold TopBatch.read
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, frame_nat (by omega)]
  have : 0x92000 + 64 * j + off < 2^64 := by omega
  rw [Nat.mod_eq_of_lt (show off < 2^64 by omega), Nat.mod_eq_of_lt this]

theorem read_start (s : MachineState) {j : Nat} (hj : j < 824) :
    TopBatch.read s (frame j).toNat = listStart s j := by
  have := read_frame s hj 0 (by decide)
  rw [Nat.add_zero] at this
  rw [this, word_lo s _ 0 rfl rfl, lo32, BitVec.add_zero, toNat_zext32]; rfl

theorem read_end (s : MachineState) {j : Nat} (hj : j < 824) :
    TopBatch.read s ((frame j).toNat + 4) = listEnd s j := by
  rw [read_frame s hj 4 (by decide), word_hi s _ 4 0 rfl rfl, hi32, BitVec.add_zero, toNat_zext32]
  rfl

theorem frame_w {j : Nat} (hj : j < 824) : frame j = TopBatch.w (frame j).toNat := by
  rw [frame_nat (by omega)]; rfl

theorem tip_facts {k : Nat} (heap : Heap r s c st cur) (shape : Shape r M)
    (top : ∀ j, 2 ≤ j → j < 824 → listStart r j + 72 * cap j ≤ 2^24)
    (outEq : TopBatch.read s ((frame k).toNat + 48) = outStart r k)
    (lo : 412 ≤ k) (hk : k < 824) (ptr : s.getReg .x4 = frame k)
    (x6 : s.getReg .x6 = frame 1) :
    TopBatch.Tip s (frame k).toNat (listStart r k) (c k) (outStart r k) := by
  have fk := frame_nat (j := k) (by omega)
  have al := shape.listAlign k (by omega) hk
  have llo := shape.listLo k (by omega) hk
  have ltop := top k (by omega) hk
  have bnd := heap.bound k (by omega) hk
  refine ⟨⟨by rw [ptr, ← frame_w hk], by omega, by omega⟩, ?_, by omega, ?_, ?_, ?_, outEq,
    by omega, by unfold outStart; omega, by omega, by unfold outStart; omega,
    by unfold outStart; have : cap k = 5 := by unfold cap; split_ifs <;> omega
       omega⟩
  · rw [ptr, x6]; intro e; have := congrArg BitVec.toNat e
    rw [frame_nat (by omega), frame_nat (by decide)] at this; omega
  · rw [read_frame s hk 16 (by decide), word_lo s _ 16 rfl rfl,
      lo32, heap.static shape (by omega) hk 16 (by decide) (by decide) (by decide) (by decide)]
    have := shape.left k (by omega) hk
    rw [if_neg (by omega)] at this
    have e : lo32 r (frame k + 16#64) = 0 := this
    unfold lo32 at e; rw [e]; rfl
  · rw [read_start s hk, heap.start k (by omega) hk]
  · rw [read_end s hk, heap.finish k (by omega) hk]

theorem seek_full_any (code : CodeAt im b TopSeek.code) (heap : Heap r s c st cur)
    (shape : Shape r M) {k : Nat} (lo : 2 ≤ k) (hk : k < 824) (pc : s.pc = b)
    (ptr : s.getReg .x4 = frame k) (x6 : s.getReg .x6 = frame 1) (full : c k = cap k) :
    ∃ t, Steps im s 4 4 t ∧ Kept s t ∧ t.pc = loc b 159 ∧ t.getReg .x4 = frame k := by
  have rootF : TopSeek.root s = false := by
    rw [TopSeek.root, ptr, x6]; simpa using frame_ne_one lo hk
  have endN : (TopSeek.word s (frame k) 4).toNat = listStart r k + 32 * c k := by
    rw [word_hi s _ 4 0 rfl rfl, hi32, BitVec.add_zero, toNat_zext32,
      ← heap.finish k lo hk]; rfl
  have limN : (TopSeek.word s (frame k) 8).toNat = listStart r k + 32 * cap k := by
    rw [word_lo s _ 8 rfl rfl, lo32,
      heap.static shape (by omega) hk 8 (by decide) (by decide) (by decide) (by decide)]
    exact shape.limit k lo hk
  have fullT : TopSeek.full s = true := by
    unfold TopSeek.full TopSeek.field; rw [ptr]
    simp only [BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [endN, limN, full]; omega
  obtain ⟨t, run, tpc, x4, keep⟩ := TopSeek.seek code pc (ptr.symm ▸ frame_span hk)
  simp only [TopSeek.seekPC, TopSeek.seekCost, rootF, fullT, Bool.false_eq_true, if_false,
    if_true] at run tpc
  exact ⟨t, run, keep, tpc, by rw [x4, ptr]⟩

theorem finish_full_tip (code : CodeAt im b TopSeek.code)
    (batch : CodeAt im (loc b 159) TopBatch.code)
    (heap : Heap r s c st cur) (shape : Shape r M)
    (top : ∀ j, 2 ≤ j → j < 824 → listStart r j + 72 * cap j ≤ 2^24) {k : Nat}
    (lo : 412 ≤ k) (hk : k < 824) (pc : s.pc = b) (ptr : s.getReg .x4 = frame k)
    (x6 : s.getReg .x6 = frame 1) (x7 : s.getReg .x7 = 1) (full : c k = cap k)
    (outEq : TopBatch.read s ((frame k).toNat + 48) = outStart r k) :
    ∃ t u n, Steps im s (4 + n) (4 + n) u ∧ Kept s t ∧
      n = TopBatch.tipCost t (frame k).toNat (listStart r k) (c k) ∧
      TopBatch.FinishedTip (loc b 159) t u (frame k).toNat (listStart r k) (c k) (outStart r k) := by
  obtain ⟨t, run, keep, tpc, tx4⟩ := seek_full_any code heap shape (by omega) hk pc ptr x6 full
  have g (q : Word) : t.getMem q = s.getMem q := by simp only [MachineState.getMem, keep.mem]
  have ht := heap.congr keep.mem
  have tx6 : t.getReg .x6 = frame 1 := (keep.regs .x6 (by decide)).trans x6
  have tx7 : t.getReg .x7 = 1 := (keep.regs .x7 (by decide)).trans x7
  have tout : TopBatch.read t ((frame k).toNat + 48) = outStart r k := by
    unfold TopBatch.read MachineState.getWord32 at outEq ⊢
    simpa only [g] using outEq
  have tip := tip_facts ht shape top tout lo hk tx4 tx6
  obtain ⟨u, run2, fin⟩ := TopBatch.finish_tip batch tpc (by rw [tx7]; decide) tip
  exact ⟨t, u, _, run.trans run2, keep, rfl, fin⟩
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
variable {im : Image} {b : Word} {r s : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem tip_insert_one (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (heap : Heap r s c st cur) (shape : Shape r M) (rec : Records s) (ports : TopHash.Ports s)
    {k : Nat} (pc : s.pc = b) (ptr : s.getReg .x4 = frame k) (x6 : s.getReg .x6 = frame 1)
    (x7 : s.getReg .x7 = 1) (lo : 412 ≤ k) (hk : k < 824) (room : c k < cap k) (hash : Hash) :
    ∃ v o, FixedSegment im hash (Eq v) s 1 o ∧ o ≤ 7 * c k + 93 ∧ v.pc = b ∧
      v.getReg .x4 = frame k ∧ Heap r v (Function.update c k (c k + 1)) st cur ∧ Records v ∧
      (∀ i, i ∉ storeScratch → v.getReg i = s.getReg i) ∧
      (∀ q, q ≠ frame k → ¬ portArea q → ¬ listArea r k q → v.getMem q = s.getMem q) := by
  obtain ⟨span, roomW, tipW, ready, space, fit, modEq, aligned, entries, slotRoom, fa, before⟩ :=
    heap.tip_inputs shape ports ptr lo hk room
  have nr : s.getReg .x4 ≠ s.getReg .x6 := by
    rw [ptr, x6]; intro e; have := congrArg BitVec.toNat e
    rw [frame_nat (by omega), frame_nat (by decide)] at this; omega
  obtain ⟨t, u, v, kk, run, hkk, exit, vpc, keep, x4t, _, _, saved⟩ :=
    tip_event_any seek tips twins pc nr span roomW tipW ready space fit modEq
      aligned entries slotRoom fa before hash
  have store : Store s t u v (c k) (TopSeek.loc b 65 + 308) :=
    ⟨keep.mem, x4t, ⟨_, _, _, _, saved⟩, exit⟩
  have hv := heap.after_store shape ptr (by omega) hk room store
  have memKeep := store_mem heap shape ptr (by omega) hk room store
  have regs (i : Reg) (hi : i ∉ storeScratch) : v.getReg i = s.getReg i :=
    Store.regs keep saved exit i hi
  refine ⟨v, 6 + (79 + kk), run.fixed, by omega, ?_, ?_, hv,
    Records.after_tip rec shape heap hv lo hk memKeep, regs, memKeep⟩
  · rw [vpc, x7, target_one]
  · rw [exit.regs .x4 (by decide)]
    obtain ⟨p, parsed, _, entry⟩ := saved
    rw [entry.kept .x4 (by decide), parsed.regs .x4 (by decide), x4t, ptr]
end
section
open ShrincsGolf RiscvZkvm.Rv64
variable {q s t : MachineState}

structure Done (q s : MachineState) (j n : Nat) : Prop where
  complete : TopBatch.read s ((frame j).toNat + 44) = listStart q j + 32 * n
  out : ∃ ys : List Nat, ys.length ≤ cap j ∧
    TopBatch.read s ((frame j).toNat + 52) = outStart q j + 4 * ys.length ∧
    TopBatch.Output s (outStart q j) ys ∧ ∀ p ∈ ys, ∃ i, i < 2 * cap j ∧ p = listStart q j + 32 * i

def doneRegion (q : MachineState) (j x : Nat) : Prop :=
  x = (frame j).toNat + 44 ∨ x = (frame j).toNat + 52 ∨
    ∃ i, i < cap j ∧ x = outStart q j + 4 * i

theorem Output.transport {d : Nat} {ys : List Nat} (h : TopBatch.Output s d ys)
    (agree : ∀ i, i < ys.length → TopBatch.read t (d + 4*i) = TopBatch.read s (d + 4*i)) :
    TopBatch.Output t d ys := by
  induction ys generalizing d with
  | nil => trivial
  | cons p rest ih =>
    obtain ⟨hd, tl⟩ := h
    refine ⟨?_, ih tl fun i hi => ?_⟩
    · have := agree 0 (by simp); simpa using this.trans hd
    · have := agree (i+1) (by simp; omega)
      rw [show d + 4 * (i+1) = d + 4 + 4 * i by ring] at this; exact this

theorem Done.transport {j n : Nat} (h : Done q s j n)
    (agree : ∀ x, doneRegion q j x → TopBatch.read t x = TopBatch.read s x) : Done q t j n := by
  obtain ⟨ys, len, used, data, slots⟩ := h.out
  refine ⟨(agree _ (.inl rfl)).trans h.complete, ys, len,
    (agree _ (.inr (.inl rfl))).trans used,
    Output.transport data fun i hi => agree _ (.inr (.inr ⟨i, by omega, rfl⟩)), slots⟩

theorem read_of_word {n : Nat} (h : t.getMem (alignToDword (TopBatch.w n)) =
    s.getMem (alignToDword (TopBatch.w n))) : TopBatch.read t n = TopBatch.read s n := by
  unfold TopBatch.read MachineState.getWord32; rw [h]

theorem align_nat {n : Nat} (hn : n < 2^64) :
    (alignToDword (TopBatch.w n)).toNat = n - n % 8 := by
  rw [alignToDword_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
end
#print axioms Done.transport
#print axioms read_of_word
end Alias29.U2752.SignerLog.HT3Walk

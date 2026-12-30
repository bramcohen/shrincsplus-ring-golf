import SignLogHT3JoinOk2752
import TopReturn2752

/-!
The first-pass root exit (docs/reduction/SignLogHT3WalkReturn2752.md, "The exit at 0x1010",
first bullet). A root match at `loc 43` (`Exit.inr`) stores the cursor, orders the two slots
(`TopSeek.matched`, 5 steps), takes the root branch at `matched` (1 step) and reaches the
offer test at `rb + 0x5c0` with mode zero.

* `Exit.root_offer` : the offer state carries `Saved` for the return link, the two slots
  `InList` for frames 2 and 3, `Records`, and the walk's heap.
* `Exit.root_selected` : with `x26 = 0`, `Code.accept`'s path returns at `ra` in 16 steps,
  flag one and the limbs of the two slots.
* `Exit.root_restart` : with `x26 ≠ 0`, the offer jumps to `rb + 0x4b4` (the restart at the
  batch entry) in 8 steps.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc Span Kept)

variable {im : Image} {b rb ra : Word} {r s u : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

/-- `matched` on the root: `x4 = x6` takes the branch to the root offer. -/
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

/-- The state at the root offer. -/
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
  -- matched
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
  -- the root branch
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

#print axioms Exit.root_offer
#print axioms RootOffer.selected
#print axioms RootOffer.restart

end Alias29.U2752.SignerLog.HT3Walk

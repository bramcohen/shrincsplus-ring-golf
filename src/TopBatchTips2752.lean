import TopBatchDispatch2752

/-! On a full list the second pass saves END as COMPLETE. An internal
list moves to pair combination. A tip emits its record pointers, saves
the output cursor and enters the shared in-place filter. -/

namespace Alias29.U2752.TopBatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 800000

variable {im : Image} {p : Word} {s t : MachineState} {f d a n : Nat}

/-- Metadata through USED is valid. END occupies the upper half next
to START and COMPLETE occupies the upper half next to TRIPLE. -/
structure Meta (s : MachineState) (f : Nat) : Prop where
  ptr : s.getReg .x4 = w f
  aligned : f%4 = 0
  bound : f+56 ≤ 2^24

theorem Meta.valid (m : Meta s f) {k : Nat} (hk : k ≤ 52) (al : k%4 = 0) :
    Valid (f+k) := by
  obtain ⟨_, align, bd⟩ := m
  unfold Valid
  omega

def completed (s : MachineState) (f : Nat) := put s (f+44) (read s (f+4))

/-- Tip output and dispatch use the same 13 instructions in every
tree. The entry branch and final jump depend on the caller layout. -/
structure TipSite (im : Image) (p first target : Word) : Prop where
  body : Slice im p 4
  enter : ∀ s : MachineState, s.pc = first → s.getReg .x7 ≠ 0 →
    Steps im s 1 1 (s.setPC (atPC p 4))
  exit : ∀ s : MachineState, s.pc = atPC p 17 → Steps im s 1 1 (s.setPC target)

theorem tipSite (hc : CodeAt im p code) : TipSite im p p (atPC p 51) := by
  refine ⟨CodeAt.sub hc 4 13 (by decide),?_,?_⟩
  · intro s pc mode
    refine op hc 0 (inst := .BNE .x7 .x0 16) (by simpa [atPC,w] using pc) ?_ rfl rfl
    rw [classify_sound (m := .branch .ne .x7 .x0 16) rfl, Micro.exec, CmpOp.eval, pc,
      show s.getReg .x0 = 0 from rfl, if_pos (bne_iff_ne.mpr mode)]
    rfl
  · intro u pc
    refine op hc 17 (inst := .JAL .x0 136) pc ?_ rfl rfl
    change some (u.setPC (u.pc + signExtend21 136)) = _
    rw [pc]
    unfold atPC; rw [BitVec.add_assoc]; rfl

variable {first target : Word}

theorem TipSite.finish_list (hc : TipSite im p first target) (pc : s.pc = first)
    (mode : s.getReg .x7 ≠ 0) (m : Meta s f) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = (if read s (f+16) = 0 then atPC p 8 else combine p) ∧
      t.getReg .x8 = w (read s (f+16)) ∧ RegsPreserved [.x8] s t ∧
      t.mem = (completed s f).mem ∧ read t (f+44) = read s (f+4) := by
  have start := hc.enter s pc mode
  let u := s.setPC (atPC p 4)
  have last := sliceNext hc.body 4 (s := u) rfl
    (ld u .x8 .x4 4 (b := f) (k := 4) m.ptr rfl (m.valid (by decide) (by decide))) rfl rfl
  let v := (u.setReg .x8 (w (read s (f+4)))).setPC (atPC p 5)
  have save := sliceNext hc.body 5 (s := v) rfl
    (sw v .x4 .x8 44 (b := f) (k := 44) (v := read s (f+4)) m.ptr rfl
      (m.valid (by decide) (by decide)) rfl) rfl rfl
  let x := (put v (f+44) (read s (f+4))).setPC (atPC p 6)
  have left := sliceNext hc.body 6 (s := x) rfl
    (ld x .x8 .x4 16 (b := f) (k := 16) m.ptr rfl (m.valid (by decide) (by decide))) rfl rfl
  let y := (x.setReg .x8 (w (read x (f+16)))).setPC (atPC p 7)
  have eq : read x (f+16) = read s (f+16) :=
    read_other s _ (m.valid (k := 44) (by decide) (by decide))
      (m.valid (k := 16) (by decide) (by decide)) (by omega)
  have x8 : y.getReg .x8 = w (read s (f+16)) := congrArg w eq
  have branch : Steps im y 1 1
      (y.setPC (if read s (f+16) = 0 then atPC p 8 else combine p)) := by
    refine sliceOp hc.body 7 (inst := .BNE .x8 .x0 44) rfl ?_ rfl rfl
    have test : (w (read s (f+16)) != (0 : Word)) = true ↔ read s (f+16) ≠ 0 := by
      have lt : read s (f+16) < 2^32 := (s.getWord32 _).isLt
      rw [bne_iff_ne, Ne, ← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by omega)]
      rfl
    rw [classify_sound (m := .branch .ne .x8 .x0 44) rfl, Micro.exec, CmpOp.eval, x8,
      show y.getReg .x0 = 0 from rfl, if_congr test rfl rfl,
      show y.pc = atPC p 7 from rfl, plusPC]
    rw [show atPC p 7 + 44 = combine p by unfold combine atPC; rw [BitVec.add_assoc]; rfl]
    split_ifs <;> first | rfl | contradiction
  refine ⟨_, (((start.trans last).trans save).trans left).trans branch, rfl, x8, ?_, rfl,
    read_same s _ (v := read s (f+4)) (s.getWord32 _).isLt⟩
  intro r hr
  cases r <;> first | rfl | exact absurd (by decide) hr

def tips : Nat → Nat → List Nat
  | _, 0 => []
  | a, n+1 => a :: tips (a+32) n

@[simp] theorem tips_length (a n : Nat) : (tips a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [tips, List.length_cons, ih]

private theorem test_tip (hc : TipSite im p first target) (pc : s.pc = atPC p 11)
    (cur : s.getReg .x8 = w a) (stop : s.getReg .x9 = w (a+32*n)) (hi : a+32*n ≤ 2^24) :
    Steps im s 1 1 (s.setPC (if n = 0 then atPC p 16 else atPC p 12)) := by
  refine sliceOp hc.body 11 (inst := .BGEU .x8 .x9 20) pc ?_ rfl rfl
  rw [classify_sound (m := .branch .geu .x8 .x9 20) rfl, Micro.exec, CmpOp.eval, cur, stop,
    BitVec.ult, small (by omega), small hi, pc, plusPC]
  rw [show atPC p 11 + 20 = atPC p 16 by unfold atPC; rw [BitVec.add_assoc]; rfl]
  split_ifs <;> first | rfl | simp_all

/-- Emit one 32-bit pointer per 32-byte record. -/
theorem TipSite.tip_out (hc : TipSite im p first target) (pc : s.pc = atPC p 11)
    (cur : s.getReg .x8 = w a) (stop : s.getReg .x9 = w (a+32*n))
    (pos : s.getReg .x13 = w d) (valid : a+32*n ≤ 2^24) (al : d%4 = 0)
    (bound : d+4*n ≤ 2^24) :
    ∃ t, Steps im s (5*n+1) (5*n+1) t ∧ t.pc = atPC p 16 ∧
      t.getReg .x13 = w (d+4*n) ∧ RegsPreserved [.x8,.x13] s t ∧
      Compacted s t d (tips a n) := by
  induction n generalizing s a d with
  | zero =>
    have test := test_tip hc pc cur stop valid
    exact ⟨_, test, rfl, pos, fun _ _ => MachineState.getReg_setPC, trivial,
      fun _ _ _ => rfl, fun _ _ => rfl⟩
  | succ n ih =>
    have test := test_tip hc pc cur stop valid
    have ok : Valid d := ⟨al, by omega⟩
    let u := s.setPC (atPC p 12)
    have write := sliceNext hc.body 12 (s := u) rfl
      (sw u .x13 .x8 0 (b := d) (k := 0) (v := a) pos rfl ok cur) rfl rfl
    let v := (put s d a).setPC (atPC p 13)
    have plus : ordinaryStep v (.base (.ADDI .x8 .x8 32)) =
        some ((v.setReg .x8 (w (a+32))).setPC (v.pc+4)) := by
      rw [classify_sound (m := .alu .x8 .add (.reg .x8) (.imm (w 32))) rfl, Micro.exec,
        Src.eval, Src.eval, BinOp.eval, show v.getReg .x8 = w a from cur, bv_ofNat_add]
    have adv := sliceNext hc.body 13 (s := v) rfl plus rfl rfl
    let x := (v.setReg .x8 (w (a+32))).setPC (atPC p 14)
    have more := sliceNext hc.body 14 (s := x) rfl (stepAdd x .x13 d 4 pos rfl) rfl rfl
    let y := (x.setReg .x13 (w (d+4))).setPC (atPC p 15)
    have back : Steps im y 1 1 (y.setPC (atPC p 11)) := by
      refine sliceOp hc.body 15 (inst := .JAL .x0 (-16)) rfl ?_ rfl rfl
      change some (y.setPC (atPC p 15 + signExtend21 (-16))) = _
      unfold atPC; rw [BitVec.add_assoc]; rfl
    let z := y.setPC (atPC p 11)
    have end' : z.getReg .x9 = w (a+32+32*n) := by
      rw [show a+32+32*n = a+32*(n+1) by omega]
      exact stop
    have r : RegsPreserved [.x8,.x13] s z := by
      intro reg hr
      cases reg <;> first | rfl | exact absurd (by decide) hr
    obtain ⟨t, run, done, dst, keep, written⟩ := ih (s := z) (a := a+32) (d := d+4)
      rfl rfl end' rfl (by omega) (by omega) (by omega)
    have step := (((test.trans write).trans adv).trans more).trans back
    refine ⟨t, (step.trans run).of_eq (by omega) (by omega), done, ?_,
      r.trans keep (fun _ h => h) (fun _ h => h), written.cons rfl ok (by omega)⟩
    rw [dst, show d+4+4*n = d+4*(n+1) by omega]

private theorem tip_start (hc : TipSite im p first target) (pc : s.pc = atPC p 8)
    (m : Meta s f) : ∃ t, Steps im s 3 3 t ∧ t.pc = atPC p 11 ∧
      t.getReg .x8 = w (read s f) ∧ t.getReg .x9 = w (read s (f+4)) ∧
      t.getReg .x13 = w (read s (f+48)) ∧ RegsPreserved filterRegs s t ∧ t.mem = s.mem := by
  have first := sliceNext hc.body 8 pc (ld s .x8 .x4 0 (k := 0) m.ptr rfl (m.valid (by decide) (by decide))) rfl rfl
  let u := (s.setReg .x8 (w (read s f))).setPC (atPC p 9)
  have last := sliceNext hc.body 9 (s := u) rfl
    (ld u .x9 .x4 4 (b := f) (k := 4) m.ptr rfl (m.valid (by decide) (by decide))) rfl rfl
  let v := (u.setReg .x9 (w (read s (f+4)))).setPC (atPC p 10)
  have pos := sliceNext hc.body 10 (s := v) rfl
    (ld v .x13 .x4 48 (b := f) (k := 48) m.ptr rfl (m.valid (by decide) (by decide))) rfl rfl
  refine ⟨_, (first.trans last).trans pos, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro r hr
  cases r <;> first | rfl | exact absurd (by decide) hr

theorem TipSite.tip_end (hc : TipSite im p first target) (pc : s.pc = atPC p 16)
    (m : Meta s f) (pos : s.getReg .x13 = w d) :
    Steps im s 2 2 ((put s (f+52) d).setPC target) := by
  have write := sliceNext hc.body 16 pc
    (sw s .x4 .x13 52 (k := 52) m.ptr rfl (m.valid (by decide) (by decide)) pos) rfl rfl
  let u := (put s (f+52) d).setPC (atPC p 17)
  exact write.trans (hc.exit u rfl)

def tipItems (s : MachineState) (a n : Nat) : Items :=
  (tips a n).map fun ptr => (ptr, read s (ptr+28))

@[simp] theorem item_count (s : MachineState) (a n : Nat) : (tipItems s a n).length = n := by
  simp [tipItems]

private theorem listed_tips {i : Nat} (data : Output t i (tips a n)) (al : a % 4 = 0)
    (bound : a+32*n ≤ d) (hd : d ≤ 2^24)
    (flags : ∀ q, Valid q → a ≤ q → q+4 ≤ d → read t q = read s q) :
    Listed t d i (tipItems s a n) := by
  induction n generalizing a i with
  | zero => trivial
  | succ n ih =>
    rw [tips] at data
    have valid : Valid (a+28) := ⟨by omega, by omega⟩
    exact ⟨data.1, valid, by omega, flags _ valid (by omega) (by omega),
      ih data.2 (by omega) (by omega) (fun q v l e => flags q v (by omega) e)⟩

structure Tip (s : MachineState) (f a n d : Nat) : Prop where
  base : Meta s f
  notRoot : s.getReg .x4 ≠ s.getReg .x6
  lo : 64 ≤ f
  left : read s (f+16) = 0
  first : read s f = a
  last : read s (f+4) = a + 32*n
  out : read s (f+48) = d
  align : a%4 = 0
  alignOut : d%4 = 0
  apart : f+56 ≤ a
  room : a + 32*n ≤ d
  limit : d + 4*n ≤ 2^24

/-- Memory effect up to the filter. The two metadata writes change
COMPLETE and USED. The emitted pointers cover the whole tip list. -/
structure Emitted (s t : MachineState) (f a n d : Nat) : Prop where
  complete : read t (f+44) = a+32*n
  out : read t (f+48) = d
  used : read t (f+52) = d+4*n
  items : Listed t d d (tipItems s a n)
  regs : RegsPreserved filterRegs s t
  words : ∀ q, Valid q → q ≠ f+44 → q ≠ f+52 →
    (q < d ∨ d+4*n ≤ q) → read t q = read s q
  mem : ∀ z : Word, (z.toNat+8 ≤ f+44 ∨ f+56 ≤ z.toNat) →
    (z.toNat+8 ≤ d ∨ d+4*n ≤ z.toNat) → t.getMem z = s.getMem z

theorem TipSite.emit_all (hc : TipSite im p first target) (pc : s.pc = first)
    (mode : s.getReg .x7 ≠ 0) (tip : Tip s f a n d) :
    ∃ t, Steps im s (11+5*n) (11+5*n) t ∧ t.pc = target ∧ Emitted s t f a n d := by
  have m := tip.base
  have sep := tip.apart
  have room := tip.room
  have bound := tip.limit
  have v44 := m.valid (k := 44) (by decide) (by decide)
  have v52 := m.valid (k := 52) (by decide) (by decide)
  obtain ⟨u, full, jump, -, regs, mem, c⟩ := hc.finish_list pc mode m
  rw [if_pos tip.left] at jump
  have same (q : Nat) (h : Valid q) (ne : q ≠ f+44) : read u q = read s q :=
    (read_congr mem q).trans (read_other _ _ v44 h (Ne.symm ne))
  have m' : Meta u f := ⟨(regs _ (by decide)).trans m.ptr, m.aligned, m.bound⟩
  obtain ⟨v, init, start, cur, stop, pos, r, noWrite⟩ := tip_start hc jump m'
  rw [same f (m.valid (k := 0) (by decide) (by decide)) (by omega), tip.first] at cur
  rw [same _ (m.valid (by decide) (by decide)) (by omega), tip.last] at stop
  rw [same _ (m.valid (by decide) (by decide)) (by omega), tip.out] at pos
  obtain ⟨y, loop, done, dest, keep, written⟩ :=
    hc.tip_out start cur stop pos (by omega) tip.alignOut bound
  have all := (regs.trans r (c := filterRegs) (by decide) (fun _ h => h)).trans keep
    (c := filterRegs) (fun _ h => h) (by decide)
  have m'' : Meta y f := ⟨(all _ (by decide)).trans m.ptr, m.aligned, m.bound⟩
  have endRun := hc.tip_end done m'' dest
  let z := (put y (f+52) (d+4*n)).setPC target
  have other (q : Nat) (ok : Valid q) (ne : q ≠ f+52) : read z q = read y q :=
    read_other y _ v52 ok (Ne.symm ne)
  have kept (q : Nat) (ok : Valid q) (ne : q ≠ f+52) (out : q < d ∨ d+4*n ≤ q) :
      read z q = read u q := by
    rw [other _ ok ne, written.words _ ok (by rwa [tips_length]), read_congr noWrite]
  have frame (q : Nat) (ok : Valid q) (ne1 : q ≠ f+44) (ne2 : q ≠ f+52)
      (out : q < d ∨ d+4*n ≤ q) : read z q = read s q :=
    (kept q ok ne2 out).trans (same q ok ne1)
  have data : Output z d (tips a n) :=
    output_after written.data tip.alignOut (by rwa [tips_length])
      (fun q ok ge => other q ok (by omega))
  refine ⟨z, (((full.trans init).trans loop).trans endRun).of_eq (by omega) (by omega),
    rfl, (kept _ v44 (by omega) (by omega)).trans (c.trans tip.last),
    (frame _ (m.valid (by decide) (by decide)) (by omega) (by omega) (by omega)).trans tip.out,
    read_same y _ (by omega), listed_tips data tip.align room (by omega) ?_,
    ?_, frame, ?_⟩
  · intro q ok low hi
    exact frame q ok (by omega) (by omega) (by omega)
  · intro reg hr
    exact (show z.getReg reg = y.getReg reg by cases reg <;> rfl).trans (all reg hr)
  · intro q low hi
    refine (mem_other y (d+4*n) v52 q (by omega)).trans
      ((written.mem q (by rwa [tips_length])).trans ((congrFun noWrite q).trans
        ((congrFun mem q).trans (mem_other _ _ v44 q (by omega)))))

def tipCost (s : MachineState) (f a n : Nat) :=
  16 + 10*n + 3*(survivors (tipItems s a n)).length + endCost f (s.getReg .x6)

structure FinishedAt (pair next : Word) (s t : MachineState) (f a n d : Nat) : Prop where
  pc : t.pc = (if w (f-64) = s.getReg .x6 then pair else next)
  cursor : t.getReg .x4 = w (f-64)
  mode : t.getReg .x7 = (if w (f-64) = s.getReg .x6 then s.getReg .x7 else 1)
  regs : RegsPreserved [.x4,.x7,.x8,.x9,.x13,.x14,.x15] s t
  complete : read t (f+44) = a + 32*n
  used : read t (f+52) = d + 4*(survivors (tipItems s a n)).length
  data : Output t d (survivors (tipItems s a n))
  words : ∀ q, Valid q → q ≠ f+44 → q ≠ f+52 →
    (q < d ∨ d+4*n ≤ q) → read t q = read s q
  mem : ∀ z : Word, (z.toNat+8 ≤ f+44 ∨ f+56 ≤ z.toNat) →
    (z.toNat+8 ≤ d ∨ d+4*n ≤ z.toNat) → t.getMem z = s.getMem z

/-- From a second-pass full tip, produce the stable sequence of pointers
with zero flags in the original memory. Both exits move to the previous
heap index, even for an empty list or an all-flagged list. -/
theorem TipSite.finish_tip {q no next : Word} (hc : TipSite im p first (atPC q 51))
    (filter : FilterSite im q no (combine p) next) (pc : s.pc = first)
    (mode : s.getReg .x7 ≠ 0) (tip : Tip s f a n d) :
    ∃ t, Steps im s (tipCost s f a n) (tipCost s f a n) t ∧ FinishedAt (combine p) next s t f a n d := by
  obtain ⟨u, run, jump, out⟩ := hc.emit_all pc mode tip
  have room := tip.room
  have sep := tip.apart
  have x4 := out.regs .x4 (by decide)
  have x6 := out.regs .x6 (by decide)
  have x7 := out.regs .x7 (by decide)
  have ne : u.getReg .x4 ≠ u.getReg .x6 := by rw [x4, x6]; exact tip.notRoot
  obtain ⟨t, steps, done⟩ :=
    filter.run jump ne (x4.trans tip.base.ptr) tip.lo tip.base.aligned (by omega)
      out.out tip.alignOut out.items (by rw [item_count]; exact out.used)
      (by rw [item_count]; exact tip.limit)
  rw [x6] at steps
  have time : 11+5*n + (4+price (tipItems s a n)+endCost f (s.getReg .x6)) = tipCost s f a n := by
    rw [price, item_count, tipCost]
    omega
  have le := survivors_length (tipItems s a n)
  rw [item_count] at le
  refine ⟨t, (run.trans steps).of_eq time time, ?_, done.cursor, ?_,
    out.regs.trans done.regs (by decide) (fun _ h => h), ?_, done.used, done.data, ?_, ?_⟩
  · rw [done.pc, x6]
  · rw [done.mode, x6, x7]
  · exact (done.words _ (tip.base.valid (k := 44) (by decide) (by decide))
      (by omega) (by omega)).trans out.complete
  · intro q ok ne1 ne2 away
    exact (done.words q ok ne2 (by omega)).trans (out.words q ok ne1 ne2 away)
  · intro q low high
    exact (done.mem q (by omega) (by omega)).trans (out.mem q low high)

theorem finish_list (hc : CodeAt im p code) (pc : s.pc = p)
    (mode : s.getReg .x7 ≠ 0) (m : Meta s f) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = (if read s (f+16) = 0 then atPC p 8 else combine p) ∧
      t.getReg .x8 = w (read s (f+16)) ∧ RegsPreserved [.x8] s t ∧
      t.mem = (completed s f).mem ∧ read t (f+44) = read s (f+4) := by
  exact (tipSite hc).finish_list pc mode m

theorem tip_out (hc : CodeAt im p code) (pc : s.pc = atPC p 11)
    (cur : s.getReg .x8 = w a) (stop : s.getReg .x9 = w (a+32*n))
    (pos : s.getReg .x13 = w d) (valid : a+32*n ≤ 2^24) (al : d%4 = 0)
    (bound : d+4*n ≤ 2^24) :
    ∃ t, Steps im s (5*n+1) (5*n+1) t ∧ t.pc = atPC p 16 ∧
      t.getReg .x13 = w (d+4*n) ∧ RegsPreserved [.x8,.x13] s t ∧
      Compacted s t d (tips a n) := by
  exact (tipSite hc).tip_out pc cur stop pos valid al bound

theorem tip_end (hc : CodeAt im p code) (pc : s.pc = atPC p 16)
    (m : Meta s f) (pos : s.getReg .x13 = w d) :
    Steps im s 2 2 ((put s (f+52) d).setPC (atPC p 51)) := by
  exact (tipSite hc).tip_end pc m pos

theorem emit_all (hc : CodeAt im p code) (pc : s.pc = p)
    (mode : s.getReg .x7 ≠ 0) (tip : Tip s f a n d) :
    ∃ t, Steps im s (11+5*n) (11+5*n) t ∧ t.pc = atPC p 51 ∧ Emitted s t f a n d := by
  exact (tipSite hc).emit_all pc mode tip

structure FinishedTip (p : Word) (s t : MachineState) (f a n d : Nat) : Prop where
  pc : t.pc = (if w (f-64) = s.getReg .x6 then combine p else seek p)
  cursor : t.getReg .x4 = w (f-64)
  mode : t.getReg .x7 = (if w (f-64) = s.getReg .x6 then s.getReg .x7 else 1)
  regs : RegsPreserved [.x4,.x7,.x8,.x9,.x13,.x14,.x15] s t
  complete : read t (f+44) = a + 32*n
  used : read t (f+52) = d + 4*(survivors (tipItems s a n)).length
  data : Output t d (survivors (tipItems s a n))
  words : ∀ q, Valid q → q ≠ f+44 → q ≠ f+52 →
    (q < d ∨ d+4*n ≤ q) → read t q = read s q
  mem : ∀ z : Word, (z.toNat+8 ≤ f+44 ∨ f+56 ≤ z.toNat) →
    (z.toNat+8 ≤ d ∨ d+4*n ≤ z.toNat) → t.getMem z = s.getMem z

theorem finish_tip (hc : CodeAt im p code) (pc : s.pc = p)
    (mode : s.getReg .x7 ≠ 0) (tip : Tip s f a n d) :
    ∃ t, Steps im s (tipCost s f a n) (tipCost s f a n) t ∧ FinishedTip p s t f a n d := by
  obtain ⟨u,run,x⟩ := (tipSite hc).finish_tip (filterSite hc) pc mode tip
  exact ⟨u,run,x.pc,x.cursor,x.mode,x.regs,x.complete,x.used,x.data,x.words,x.mem⟩

end Alias29.U2752.TopBatch

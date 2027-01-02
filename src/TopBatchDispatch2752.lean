import TopBatchFilter2752

/-! The batch dispatch and the complete filter path for the two HT3 images. -/

namespace Alias29.U2752.TopBatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 800000

variable {im : Image} {p : Word} {s t : MachineState} {f d : Nat}

def seek (p : Word) := p - 636#64
def combine (p : Word) := atPC p 18
def miss (p : Word) := atPC p 76

private def batchCode := (code.drop 1).take 3
abbrev batch.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r4 := (.reg .x28), r7 := (.c 1#64) }, [], []⟩, (.c 0xd80#64), .jump, 3, 3⟩
theorem batch : (symRun {} batchCode 4096#64 3) = some batch.res := by rfl

/-- Restart the traversal at the last list in the heap. -/
theorem restart (hc : CodeAt im p code) (pc : s.pc = atPC p 1) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = seek p ∧ t.getReg .x4 = s.getReg .x28 ∧
      t.getReg .x7 = 1 ∧ RegsPreserved [.x4,.x7] s t ∧ t.mem = s.mem := by
  have run := symRun_reloc batch rfl (CodeAt.sub hc 1 3 (by decide)) s pc trivial
  refine ⟨_, run, ?_, rfl, rfl, SymState.regsPreserved rfl s _, rfl⟩
  unfold seek
  rw [BitVec.sub_eq_add_neg p 636#64]
  exact bv_reloc_off p 4 3456 (-636#64) (by decide)

theorem full (hc : CodeAt im p code) (pc : s.pc = p) (mode : s.getReg .x7 = 0) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = seek p ∧ t.getReg .x4 = s.getReg .x28 ∧
      t.getReg .x7 = 1 ∧ RegsPreserved [.x4,.x7] s t ∧ t.mem = s.mem := by
  have start : Steps im s 1 1 (s.setPC (atPC p 1)) := by
    refine op hc 0 (inst := .BNE .x7 .x0 16) (by simpa [atPC,w] using pc) ?_ rfl rfl
    rw [classify_sound (m := .branch .ne .x7 .x0 16) rfl, Micro.exec, mode, pc]
    rfl
  obtain ⟨t, run, done, r4, r7, keep, mem⟩ := restart hc (s := s.setPC (atPC p 1)) rfl
  exact ⟨t, start.trans run, done, r4, r7,
    fun r hr => (keep r hr).trans MachineState.getReg_setPC, mem⟩

private theorem filter_test (hc : CodeAt im p code) (pc : s.pc = atPC p 51) :
    Steps im s 1 1 (s.setPC (if s.getReg .x4 = s.getReg .x6 then miss p else atPC p 52)) := by
  refine op hc 51 (inst := .BEQ .x4 .x6 100) pc ?_ rfl rfl
  rw [classify_sound (m := .branch .eq .x4 .x6 100) rfl, Micro.exec, CmpOp.eval,
    if_congr beq_iff_eq rfl rfl, pc, plusPC]
  rw [show atPC p 51 + 100 = miss p by unfold atPC miss; rw [BitVec.add_assoc]; rfl]

/-- No root list is materialized. -/
theorem root_miss (hc : CodeAt im p code) (pc : s.pc = atPC p 51)
    (root : s.getReg .x4 = s.getReg .x6) : Steps im s 1 1 (s.setPC (miss p)) := by
  simpa only [if_pos root] using filter_test hc pc

/-- A stable filter has a shared body but can jump to three different
destinations. Its continuation instructions are checked at the use site. -/
structure FilterSite (im : Image) (p no pair next : Word) : Prop where
  body : Slice im p 52
  test : ∀ s : MachineState, s.pc = atPC p 51 → Steps im s 1 1
    (s.setPC (if s.getReg .x4 = s.getReg .x6 then no else atPC p 52))
  branch : ∀ s : MachineState, s.pc = atPC p 65 → Steps im s 1 1
    (s.setPC (if s.getReg .x4 = s.getReg .x6 then pair else atPC p 66))
  tail : ∀ s : MachineState, s.pc = atPC p 66 → Steps im s 2 2
    ((s.setReg .x7 1).setPC next)

theorem filterSite (hc : CodeAt im p code) :
    FilterSite im p (miss p) (combine p) (seek p) := by
  refine ⟨CodeAt.sub hc 52 13 (by decide),fun _ pc => filter_test hc pc,?_,?_⟩
  · intro v pc
    refine op hc 65 (inst := .BEQ .x4 .x6 (-188)) pc ?_ rfl rfl
    rw [classify_sound (m := .branch .eq .x4 .x6 (-188)) rfl, Micro.exec,
      CmpOp.eval, if_congr beq_iff_eq rfl rfl, pc, plusPC]
    rw [show atPC p 65 + (-188) = combine p by unfold atPC combine; rw [BitVec.add_assoc]; rfl]
  · intro y pc
    have mode := stepNext hc 66 (s := y) (inst := .ADDI .x7 .x0 1)
      (t := y.setReg .x7 1) pc rfl rfl rfl
    let z := (y.setReg .x7 1).setPC (atPC p 67)
    have jump : Steps im z 1 1 (z.setPC (seek p)) := by
      refine op hc 67 (inst := .JAL .x0 (-904)) rfl ?_ rfl rfl
      change some (z.setPC (atPC p 67 + signExtend21 (-904))) = _
      unfold atPC seek
      rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
    exact mode.trans jump

variable {no pair next : Word}

def filterRegs : List Reg := [.x8,.x9,.x13,.x14,.x15]

private theorem filter_start (hc : FilterSite im p no pair next) (pc : s.pc = atPC p 51)
    (root : s.getReg .x4 ≠ s.getReg .x6) (base : s.getReg .x4 = w f)
    (out : Valid (f+48)) (used : Valid (f+52)) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = atPC p 55 ∧
      t.getReg .x8 = w (read s (f+48)) ∧ t.getReg .x9 = w (read s (f+52)) ∧
      t.getReg .x13 = w (read s (f+48)) ∧ RegsPreserved filterRegs s t ∧ t.mem = s.mem := by
  have start := hc.test s pc
  rw [if_neg root] at start
  let u := s.setPC (atPC p 52)
  have first := sliceNext hc.body 52 (s := u) rfl (ld u .x8 .x4 48 (b := f) (k := 48) base rfl out) rfl rfl
  let v := (u.setReg .x8 (w (read s (f+48)))).setPC (atPC p 53)
  have last := sliceNext hc.body 53 (s := v) rfl (ld v .x9 .x4 52 (b := f) (k := 52) base rfl used) rfl rfl
  let z := (v.setReg .x9 (w (read s (f+52)))).setPC (atPC p 54)
  have dest := sliceNext hc.body 54 (s := z) (inst := .ADDI .x13 .x8 0) (t := z.setReg .x13 (z.getReg .x8))
    rfl (by rw [classify_sound (m := .alu .x13 .add (.reg .x8) (.imm 0#64)) rfl,
      Micro.exec, Src.eval, Src.eval, BinOp.eval, BitVec.add_zero]) rfl rfl
  refine ⟨_, ((start.trans first).trans last).trans dest, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro r hr
  cases r <;> first | rfl | exact absurd (by decide) hr

def endCost (f : Nat) (root : Word) := if w (f-64) = root then 3 else 5

private theorem finish (hc : FilterSite im p no pair next) (pc : s.pc = atPC p 63)
    (base : s.getReg .x4 = w f) (lo : 64 ≤ f) (used : Valid (f+52)) (pos : s.getReg .x13 = w d) :
    let n := endCost f (s.getReg .x6)
    ∃ t, Steps im s n n t ∧
      t.pc = (if w (f-64) = s.getReg .x6 then pair else next) ∧
      t.getReg .x4 = w (f-64) ∧ t.getReg .x7 = (if w (f-64) = s.getReg .x6 then s.getReg .x7 else 1) ∧
      RegsPreserved [.x4,.x7] s t ∧ t.mem = (put s (f+52) d).mem := by
  have write := sliceNext hc.body 63 pc (sw s .x4 .x13 52 (k := 52) base rfl used pos) rfl rfl
  let u := (put s (f+52) d).setPC (atPC p 64)
  have shift : ordinaryStep u (.base (.ADDI .x4 .x4 (-64))) =
      some ((u.setReg .x4 (w (f-64))).setPC (u.pc+4)) := by
    rw [classify_sound (m := .alu .x4 .add (.reg .x4) (.imm (-w 64))) rfl, Micro.exec,
      Src.eval, Src.eval, BinOp.eval, show u.getReg .x4 = w f from base, ← BitVec.sub_eq_add_neg,
      bv_ofNat_sub lo (by unfold Valid at used; omega)]
  have dec := sliceNext hc.body 64 (s := u) rfl shift rfl rfl
  let v := (u.setReg .x4 (w (f-64))).setPC (atPC p 65)
  have branch : Steps im v 1 1
      (v.setPC (if w (f-64) = s.getReg .x6 then pair else atPC p 66)) := hc.branch v rfl
  dsimp only [endCost]
  by_cases eq : w (f-64) = s.getReg .x6
  · rw [if_pos eq] at branch ⊢
    refine ⟨_, (write.trans dec).trans branch, (if_pos eq).symm, rfl, (if_pos eq).symm, ?_, rfl⟩
    intro r hr
    cases r <;> first | rfl | exact absurd (by decide) hr
  · rw [if_neg eq] at branch ⊢
    let y := v.setPC (atPC p 66)
    have tail := hc.tail y rfl
    refine ⟨_, ((write.trans dec).trans branch).trans tail, (if_neg eq).symm, rfl,
      (if_neg eq).symm, ?_, rfl⟩
    intro r hr
    cases r <;> first | rfl | exact absurd (by decide) hr

theorem survivors_length (xs : Items) : (survivors xs).length ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [survivors, List.length_cons]
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.le_succ_of_le ih

theorem output_after {xs : List Nat} (data : Output s d xs)
    (al : d % 4 = 0) (bound : d + 4*xs.length ≤ 2^24)
    (same : ∀ q, Valid q → d ≤ q → read t q = read s q) :
    Output t d xs := by
  induction xs generalizing d with
  | nil => trivial
  | cons x xs ih =>
    rw [List.length_cons] at bound
    obtain ⟨head,tail⟩ := data
    exact ⟨(same d ⟨al, by omega⟩ le_rfl).trans head,
      ih tail (by omega) (by omega) (fun q v h => same q v (by omega))⟩

structure FilteredAt (pair next : Word) (s t : MachineState) (f d : Nat) (xs : Items) : Prop where
  pc : t.pc = (if w (f-64) = s.getReg .x6 then pair else next)
  cursor : t.getReg .x4 = w (f-64)
  mode : t.getReg .x7 = (if w (f-64) = s.getReg .x6 then s.getReg .x7 else 1)
  regs : RegsPreserved [.x4,.x7,.x8,.x9,.x13,.x14,.x15] s t
  used : read t (f+52) = d + 4*(survivors xs).length
  data : Output t d (survivors xs)
  words : ∀ q, Valid q → q ≠ f+52 →
    (q < d ∨ d+4*(survivors xs).length ≤ q) → read t q = read s q
  mem : ∀ z : Word, (z.toNat + 8 ≤ f+52 ∨ f+56 ≤ z.toNat) →
    (z.toNat + 8 ≤ d ∨ d+4*(survivors xs).length ≤ z.toNat) → t.getMem z = s.getMem z

/-- Execute the complete nonroot filter, including the USED update
and the transfer to the parent pair combination or to the next seek. -/
theorem FilterSite.run (hc : FilterSite im p no pair next) (pc : s.pc = atPC p 51)
    (root : s.getReg .x4 ≠ s.getReg .x6) (base : s.getReg .x4 = w f)
    (lo : 64 ≤ f) (hal : f % 4 = 0) (away : f+56 ≤ d)
    (out : read s (f+48) = d) (al : d % 4 = 0)
    {xs : Items} (h : Listed s d d xs) (used : read s (f+52) = d + 4*xs.length)
    (bound : d + 4*xs.length ≤ 2^24) :
    let n := 4 + price xs + endCost f (s.getReg .x6)
    ∃ t, Steps im s n n t ∧ FilteredAt pair next s t f d xs := by
  have ok : Valid (f+52) := ⟨by omega,by omega⟩
  obtain ⟨u, first, upc, cur, stop, pos, r, mem⟩ :=
    filter_start hc pc root base ⟨by omega,by omega⟩ ok
  rw [out] at cur pos
  rw [used] at stop
  have input := Listed.move h (t := u) al bound le_rfl (fun q _ _ => read_congr mem q)
  obtain ⟨v, run, vpc, dst, r', done⟩ := compact_at hc.body upc input al al le_rfl bound cur pos stop
  have regs := r.trans r' (c := filterRegs) (fun _ h => h) (by decide)
  obtain ⟨z, last, jump, prev, next, kept, store⟩ :=
    finish hc vpc ((regs _ (by decide)).trans base) lo ok dst
  rw [regs .x6 (by decide)] at last jump next
  rw [regs .x7 (by decide)] at next
  have endBound : d + 4*(survivors xs).length ≤ 2^24 := by
    have := survivors_length xs
    omega
  have others (q : Nat) (valid : Valid q) (ne : q ≠ f+52) : read z q = read v q :=
    (read_congr store q).trans (read_other _ _ ok valid (Ne.symm ne))
  exact ⟨z, (first.trans run).trans last, jump, prev, next,
    regs.trans kept (by decide) (by decide),
    (read_congr store _).trans (read_same _ _ (by omega)),
    output_after done.data al endBound (fun q valid hq => others q valid (by omega)),
    fun q valid ne hout => (others q valid ne).trans
      ((done.words q valid hout).trans (read_congr mem q)),
    fun z' h1 h2 => (congrFun store z').trans
      ((mem_other _ _ ok z' h1).trans ((done.mem z' h2).trans (congrFun mem z')))⟩

structure Filtered (p : Word) (s t : MachineState) (f d : Nat) (xs : Items) : Prop where
  pc : t.pc = (if w (f-64) = s.getReg .x6 then combine p else seek p)
  cursor : t.getReg .x4 = w (f-64)
  mode : t.getReg .x7 = (if w (f-64) = s.getReg .x6 then s.getReg .x7 else 1)
  regs : RegsPreserved [.x4,.x7,.x8,.x9,.x13,.x14,.x15] s t
  used : read t (f+52) = d + 4*(survivors xs).length
  data : Output t d (survivors xs)
  words : ∀ q, Valid q → q ≠ f+52 →
    (q < d ∨ d+4*(survivors xs).length ≤ q) → read t q = read s q
  mem : ∀ z : Word, (z.toNat + 8 ≤ f+52 ∨ f+56 ≤ z.toNat) →
    (z.toNat + 8 ≤ d ∨ d+4*(survivors xs).length ≤ z.toNat) → t.getMem z = s.getMem z

/-- Execute the complete nonroot filter, including the USED update
and the transfer to the parent pair combination or to the next seek. -/
theorem filter_run (hc : CodeAt im p code) (pc : s.pc = atPC p 51)
    (root : s.getReg .x4 ≠ s.getReg .x6) (base : s.getReg .x4 = w f)
    (lo : 64 ≤ f) (hal : f % 4 = 0) (away : f+56 ≤ d)
    (out : read s (f+48) = d) (al : d % 4 = 0)
    {xs : Items} (h : Listed s d d xs) (used : read s (f+52) = d + 4*xs.length)
    (bound : d + 4*xs.length ≤ 2^24) :
    let n := 4 + price xs + endCost f (s.getReg .x6)
    ∃ t, Steps im s n n t ∧ Filtered p s t f d xs := by
  obtain ⟨u,steps,x⟩ := (filterSite hc).run pc root base lo hal away out al h used bound
  exact ⟨u,steps,x.pc,x.cursor,x.mode,x.regs,x.used,x.data,x.words,x.mem⟩

#print axioms full
#print axioms root_miss
#print axioms filter_run

end Alias29.U2752.TopBatch

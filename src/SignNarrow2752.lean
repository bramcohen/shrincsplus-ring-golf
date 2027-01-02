import Alias29DpMath
import SignImage2752

/-! The HT3 left-half count row of the 2,752-byte signer. Starting at the
return address of the second counts call, the image sets three pointers
and a counter. It subtracts the shifted row 10 from row 11 at each sum.
The machine run does not require either row to contain valid counts. -/

namespace Alias29.U2752.Signer.Narrow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Dp
set_option autoImplicit false
set_option maxRecDepth 5000

private def setupCode : List (BitVec 32) :=
  [0x000261b7, 0x20018193, 0x00024237, 0x0b020213, 0x000272b7, 0x20028293, 0x18e00313]

private def bodyCode : List (BitVec 32) :=
  [0x0001b383, 0x00023403, 0x408383b3, 0x0072b023, 0x00818193, 0x00820213,
   0x00828293, 0xfff30313, 0xfe0310e3]

private theorem setup_at : CodeAt image 4372 setupCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem body_at : CodeAt image 4400 bodyCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev setup.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r3 := (.c 0x26200#64), r4 := (.c 0x240b0#64), r5 := (.c 0x27200#64), r6 := (.c 0x18e#64) }, [], []⟩, (.c 0x1130#64), .fuel, 7, 7⟩
theorem setup : (symRun {} setupCode 4372#64 7) = some setup.res := by rfl
abbrev body.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x6) (.c 0xffffffffffffffff#64))
  let e1 : E := (.ld (.reg .x3))
  let e2 : E := (.ld (.reg .x4))
  let e3 : E := (.bin .sub e1 e2)
  ⟨⟨{ RegFile.init with r3 := (.bin .add (.reg .x3) (.c 8#64)), r4 := (.bin .add (.reg .x4) (.c 8#64)), r5 := (.bin .add (.reg .x5) (.c 8#64)), r6 := e0, r7 := e3, r8 := e2 }, [(⟨(some (.reg .x5)), 0#64⟩, e3)], [.valid ⟨(some (.reg .x5)), 0#64⟩ 8, .valid ⟨(some (.reg .x4)), 0#64⟩ 8, .valid ⟨(some (.reg .x3)), 0#64⟩ 8]⟩, (.ite .ne e0 (.c 0#64) (.c 0x1130#64) (.c 0x1154#64)), .branch, 9, 9⟩
theorem body : (symRun {} bodyCode 4400#64 9) = some body.res := by rfl

def addr (base i : Nat) := BitVec.ofNat 64 (base + 8 * i)

/-- The first 42 subtrahends come from the padding immediately before row 10. -/
def difference (s : MachineState) (i : Nat) :=
  s.getMem (addr 156160 i) - s.getMem (addr 147632 i)

def clobbered : List Reg := [.x3, .x4, .x5, .x6, .x7, .x8]

private structure Cursor (t : MachineState) (n : Nat) : Prop where
  pc : t.pc = if n < 398 then 4400 else 4436
  left : t.getReg .x3 = addr 156160 n
  right : t.getReg .x4 = addr 147632 n
  dst : t.getReg .x5 = addr 160256 n
  remaining : t.getReg .x6 = BitVec.ofNat 64 (398 - n)

variable {s t : MachineState} {n : Nat}

private theorem setup_run (pc : s.pc = 4372) :
    ∃ t, Steps image s 7 7 t ∧ Cursor t 0 ∧ RegsPreserved clobbered s t ∧
      ∀ a, t.getMem a = s.getMem a :=
  ⟨_, symRun_sound setup setup_at s pc trivial, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

private theorem addr_next (b i : Nat) : addr b i + 8#64 = addr b (i+1) := by
  unfold addr
  rw [Nat.mul_succ, ← Nat.add_assoc, BitVec.ofNat_add (x := b + 8 * i)]

private theorem body_run (c : Cursor s n) (hn : n < 398) :
    ∃ t, Steps image s 9 9 t ∧ Cursor t (n+1) ∧ RegsPreserved clobbered s t ∧
      t.getReg .x7 = difference s n ∧ t.getReg .x8 = s.getMem (addr 147632 n) ∧
      ∀ a, t.getMem a = if a = addr 160256 n then difference s n else s.getMem a := by
  have ok : body.res.obligs s := by
    simp only [Result.obligs, body.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BitVec.add_zero, c.left, c.right, c.dst, addr]
    exact ⟨valid8 (by omega) (by unfold MEMORY_BYTES; omega),
      valid8 (by omega) (by unfold MEMORY_BYTES; omega),
      valid8 (by omega) (by unfold MEMORY_BYTES; omega)⟩
  have sub : s.getReg .x6 + 0xffffffffffffffff#64 = BitVec.ofNat 64 (398 - (n+1)) := by
    rw [c.remaining, show 398 - n = 398 - (n+1) + 1 by omega]
    exact bv_add_neg_one (by omega)
  have branch : (s.getReg .x6 + 0xffffffffffffffff#64 != 0#64) = true ↔ n+1 < 398 := by
    rw [sub, bne_iff_ne, Ne, ← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by omega)]
    simp only [BitVec.toNat_zero]
    omega
  refine ⟨_, symRun_sound body body_at s (c.pc.trans (if_pos hn)) ok, ⟨?_, ?_, ?_, ?_, sub⟩,
    SymState.regsPreserved rfl s _, ?_, ?_, fun a => ?_⟩
  · simp only [Result.toState_pc, body.res, E.eval, CmpOp.eval, BinOp.eval, branch]
    rfl
  · change s.getReg .x3 + 8#64 = _
    rw [c.left, addr_next]
  · change s.getReg .x4 + 8#64 = _
    rw [c.right, addr_next]
  · change s.getReg .x5 + 8#64 = _
    rw [c.dst, addr_next]
  · change s.getMem (s.getReg .x3) - s.getMem (s.getReg .x4) = _
    rw [c.left, c.right]; rfl
  · exact congrArg s.getMem c.right
  · simp only [Result.toState_getMem, body.res, memEval, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, c.left, c.right, c.dst, difference]

private structure Partial (s t : MachineState) (n : Nat) : Prop where
  cursor : Cursor t n
  regs : RegsPreserved clobbered s t
  last : ∀ i, n = i + 1 →
    t.getReg .x7 = difference s i ∧ t.getReg .x8 = s.getMem (addr 147632 i)
  row : ∀ i < n, t.getMem (addr 160256 i) = difference s i
  other : ∀ a, (∀ i < n, a ≠ addr 160256 i) → t.getMem a = s.getMem a

private theorem partial_run (pc : s.pc = 4372) (hn : n ≤ 398) :
    ∃ t, Steps image s (7 + 9*n) (7 + 9*n) t ∧ Partial s t n := by
  induction n with
  | zero =>
    obtain ⟨t, steps, c, regs, mem⟩ := setup_run pc
    exact ⟨t, steps, c, regs, fun _ h => by omega, fun _ h => by omega, fun a _ => mem a⟩
  | succ n ih =>
    obtain ⟨u, steps, part⟩ := ih (by omega)
    obtain ⟨t, more, c, regs, r7, r8, changeMem⟩ := body_run part.cursor hn
    have left : u.getMem (addr 156160 n) = s.getMem (addr 156160 n) :=
      part.other _ fun _ hi => ofNat_ne (by omega) (by omega) (by omega)
    have right : u.getMem (addr 147632 n) = s.getMem (addr 147632 n) :=
      part.other _ fun _ hi => ofNat_ne (by omega) (by omega) (by omega)
    have d : difference u n = difference s n := by rw [difference, left, right]; rfl
    refine ⟨t, (steps.trans more).of_eq (by omega) (by omega), c,
      part.regs.trans regs (fun _ h => h) (fun _ h => h), ?_, ?_, ?_⟩
    · intro i hi
      obtain rfl := Nat.succ.inj hi
      exact ⟨r7.trans d, r8.trans right⟩
    · intro i hi
      rw [changeMem, d]
      by_cases eq : i = n
      · subst i; rw [if_pos rfl]
      · have ne : addr 160256 i ≠ addr 160256 n := ofNat_ne (by omega) (by omega) (by omega)
        rw [if_neg ne, part.row i (by omega)]
    · intro a outside
      rw [changeMem, if_neg (outside n (by omega))]
      exact part.other _ fun i hi => outside i (by omega)

/-- All six changed registers and the exact set of stores. -/
structure Done (s t : MachineState) : Prop where
  pc : t.pc = 4436
  regs : RegsPreserved clobbered s t
  left : t.getReg .x3 = 159344
  right : t.getReg .x4 = 150816
  dst : t.getReg .x5 = 163440
  remaining : t.getReg .x6 = 0
  value : t.getReg .x7 = difference s 397
  removed : t.getReg .x8 = s.getMem (addr 147632 397)
  row : ∀ i < 398, t.getMem (addr 160256 i) = difference s i
  other : ∀ a, (∀ i < 398, a ≠ addr 160256 i) → t.getMem a = s.getMem a

/-- Seven setup instructions, then 398 passes of nine instructions each.
The next instruction is the first word of the salt seed block. -/
theorem run (pc : s.pc = 4372) : ∃ t, Steps image s 3589 3589 t ∧ Done s t := by
  obtain ⟨t, steps, h⟩ := partial_run pc (n := 398) le_rfl
  obtain ⟨x7, x8⟩ := h.last 397 rfl
  exact ⟨t, steps, h.cursor.pc, h.regs, h.cursor.left, h.cursor.right, h.cursor.dst,
    h.cursor.remaining, x7, x8, h.row, h.other⟩

theorem Done.frame (h : Done s t) (a : Word) (ha : a.toNat < 160256 ∨ 163440 ≤ a.toNat) :
    t.getMem a = s.getMem a := by
  apply h.other
  rintro i hi rfl
  rw [addr, bv_ofNat_toNat_of_lt (by omega)] at ha
  omega

/-- The ordinary count rows remain available to the subsequent decoder. -/
theorem Done.tables (h : Done s t) (a : DpInMem s 0x10000 43 397)
    (b : DpInMem s 0x28000 54 435) :
    DpInMem t 0x10000 43 397 ∧ DpInMem t 0x28000 54 435 := by
  constructor
  · intro k hk i hi
    refine (h.frame _ ?_).trans (a k hk i hi)
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · intro k hk i hi
    refine (h.frame _ ?_).trans (b k hk i hi)
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega

/-- In natural numbers each word counts the eleven-digit left halves
with first digit below 42 and ten remaining digits below 43.
The sum is definitionally `StartCounts.cntFirst 42 43 11 i`. -/
theorem Done.count (h : Done s t) (table : DpInMem s 0x10000 43 397)
    (pad : ∀ j < 42, s.getMem (addr 147632 j) = 0) (i : Nat) (hi : i ≤ 397) :
    (t.getMem (addr 160256 i)).toNat =
      ∑ d ∈ Finset.range 42, if d ≤ i then cntW 43 10 (i - d) else 0 := by
  let sub := if 42 ≤ i then cntW 43 10 (i - 42) else 0
  have right : s.getMem (addr 147632 i) = BitVec.ofNat 64 sub := by
    unfold sub
    split
    · have eq : 147632 + 8 * i = 0x10000 + 8192 * 10 + 512 + 8 * (i - 42) := by omega
      rw [addr, eq]
      exact table 10 (by decide) _ (by omega)
    · exact pad i (by omega)
  have left : s.getMem (addr 156160 i) = BitVec.ofNat 64 (cntW 43 11 i) :=
    table 11 le_rfl i hi
  have sum : cntW 43 11 i =
      (∑ d ∈ Finset.range 42, if d ≤ i then cntW 43 10 (i - d) else 0) + sub :=
    Finset.sum_range_succ (fun d => if d ≤ i then cntW 43 10 (i - d) else 0) 42
  have bound := cnt_lt64 (w := 43) (k := 11) (by decide) le_rfl i
  rw [h.row i (by omega), difference, left, right, bv_ofNat_sub (by omega) bound,
    bv_ofNat_toNat_of_lt (by omega), sum, Nat.add_sub_cancel]

#print axioms run
#print axioms Done.count
#print axioms Done.tables

end Alias29.U2752.Signer.Narrow

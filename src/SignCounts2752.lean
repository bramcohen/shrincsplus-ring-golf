import Alias29DpRows
import SignImage2752

/-! The two WOTS count-table calls of the 2,752-byte signing image.
Both sites load the table base, half length, width and sum before a
JAL to PC 5216. The row proof also gives the zero padding used by
the left-half narrowing pass immediately after the second return. -/

namespace Alias29.U2752.Signer.Counts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Dp
set_option autoImplicit false
set_option maxRecDepth 6000

private def first : List (BitVec 32) :=
  [0x00010537, 0x00b00593, 0x02b00613, 0x18d00693, 0x364000ef]

private def second : List (BitVec 32) :=
  [0x00028537, 0x00b00593, 0x03600613, 0x1b300693, 0x350000ef]

private theorem first_at : CodeAt image 4332 first :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem second_at : CodeAt image 4352 second :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxHeartbeats 850000 in
private theorem counts_at : CodeAt image 5216 CODE_build_dp0_only :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev call₁.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x1100#64), r10 := (.c 0x10000#64), r11 := (.c 11#64), r12 := (.c 43#64), r13 := (.c 0x18d#64) }, [], []⟩, (.c 0x1460#64), .jump, 5, 5⟩
theorem call₁ : (symRun {} first 4332#64 5) = some call₁.res := by rfl
abbrev call₂.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x1114#64), r10 := (.c 0x28000#64), r11 := (.c 11#64), r12 := (.c 54#64), r13 := (.c 0x1b3#64) }, [], []⟩, (.c 0x1460#64), .jump, 5, 5⟩
theorem call₂ : (symRun {} second 4352#64 5) = some call₂.res := by rfl

def clobbered : List Reg := .x1 :: leafClob

private structure Args (s t : MachineState) (tbl w v : Nat) (ra : Word) : Prop where
  pc : t.pc = 5216
  link : t.getReg .x1 = ra
  base : t.getReg .x10 = BitVec.ofNat 64 tbl
  half : t.getReg .x11 = 11
  width : t.getReg .x12 = BitVec.ofNat 64 w
  limit : t.getReg .x13 = BitVec.ofNat 64 v
  regs : RegsPreserved clobbered s t
  mem : ∀ a, t.getMem a = s.getMem a

variable {s t : MachineState}

private theorem first_call (pc : s.pc = 4332) :
    ∃ t, Steps image s 5 5 t ∧ Args s t 0x10000 43 397 4352 :=
  ⟨_, symRun_sound call₁ first_at s pc trivial, rfl, rfl, rfl, rfl, rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

private theorem second_call (pc : s.pc = 4352) :
    ∃ t, Steps image s 5 5 t ∧ Args s t 0x28000 54 435 4372 :=
  ⟨_, symRun_sound call₂ second_at s pc trivial, rfl, rfl, rfl, rfl, rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

private structure Built (s t : MachineState) (tbl w v : Nat) (ra : Word) : Prop where
  pc : t.pc = ra
  link : t.getReg .x1 = ra
  regs : RegsPreserved clobbered s t
  frame : ∀ a : Word, (a.toNat < tbl ∨ tbl + 0x18000 ≤ a.toNat) → t.getMem a = s.getMem a
  filled : Filled tbl w (v / 4 * 4 + 4) 11 0 t

/-- The row loop starts with count 1 at sum zero in row zero. -/
private theorem init_table {tbl w v : Nat} (ht : tbl ≤ 0x28000) (hv : v ≤ 445)
    (empty : ∀ a : Word, tbl ≤ a.toNat → a.toNat < tbl + 0x18000 → s.getMem a = 0)
    (store : ∀ a, t.getMem a = if a = BitVec.ofNat 64 (cell tbl 0 64) then 1#64 else s.getMem a) :
    Filled tbl w (v / 4 * 4 + 4) 0 0 t := by
  intro i hi y hy
  rw [store]
  by_cases e : i = 0 ∧ y = 64
  · obtain ⟨rfl, rfl⟩ := e
    rw [if_pos rfl, if_pos ⟨by omega, by omega⟩]
    rfl
  · have ne : BitVec.ofNat 64 (cell tbl i y) ≠ BitVec.ofNat 64 (cell tbl 0 64) :=
      ofNat_ne (by unfold cell; omega) (by unfold cell; omega) (by unfold cell; omega)
    have zero := empty (BitVec.ofNat 64 (cell tbl i y))
    rw [bv_ofNat_toNat_of_lt (by unfold cell; omega)] at zero
    rw [if_neg ne, zero (by unfold cell; omega) (by unfold cell; omega)]
    split
    · obtain rfl : i = 0 := by omega
      rw [cntW, if_neg (by omega)]
      rfl
    · rfl

/-- Both sites call the same 47-word routine. Include the argument loads,
JAL, six instructions of initialization and the return in the bounds. -/
private theorem build {tbl w v : Nat} {ra : Word}
    (args : ∃ u, Steps image s 5 5 u ∧ Args s u tbl w v ra)
    (ret : ra &&& ~~~1#64 = ra)
    (h8 : tbl % 8 = 0) (ht : tbl ≤ 0x28000) (hw0 : 0 < w) (hw : w ≤ 54) (hv : v ≤ 445)
    (empty : ∀ a : Word, tbl ≤ a.toNat → a.toNat < tbl + 0x18000 → s.getMem a = 0) :
    ∃ t k c, k ≤ rowsCost w v 11 0 + 12 ∧ c ≤ rowsCost w v 11 0 + 12 ∧
      Steps image s k c t ∧ Built s t tbl w v ra := by
  obtain ⟨u, call, a⟩ := args
  obtain ⟨p, start, pc, r14, r15, r16, r17, regs, r11, r13, store⟩ :=
    dpI_run counts_at u a.pc h8 ht hw0 hw a.base a.width
  have init : Filled tbl w (v / 4 * 4 + 4) 0 0 p :=
    init_table ht hv (fun z lo hi => (a.mem z).trans (empty z lo hi)) store
  obtain ⟨q, k, c, hk, hc, rows, pc', filled, regs', frame⟩ :=
    rows_run counts_at h8 ht hw0 hw hv 10 0 p rfl pc init (r11.trans a.half)
      (r13.trans a.limit) r14 r15 r16 r17
  have retStep := Steps.of_ret counts_at 46 rfl q pc'
  have kept := regs.trans regs' (c := leafClob) (fun _ h => h) (fun _ h => h)
  have link := (kept .x1 (by decide)).trans a.link
  have all := a.regs.trans kept (c := clobbered) (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)
  change k ≤ rowsCost w v 11 0 at hk
  change c ≤ rowsCost w v 11 0 at hc
  refine ⟨_, _, _, by omega, by omega, ((call.trans start).trans rows).trans retStep,
    ?_, link, fun r hr => MachineState.getReg_setPC.trans (all r hr), ?_, filled⟩
  · change q.getReg .x1 &&& ~~~1#64 = ra
    rw [link, ret]
  · intro z hz
    have out : q.getMem z = p.getMem z := frame z (by simpa using hz)
    refine out.trans ?_
    have ne : z ≠ BitVec.ofNat 64 (cell tbl 0 64) := by
      intro eq
      rw [eq, bv_ofNat_toNat_of_lt (by unfold cell; omega)] at hz
      unfold cell at hz
      omega
    rw [store, if_neg ne, a.mem]

private theorem Built.table {tbl w v : Nat} {ra : Word} (b : Built s t tbl w v ra) :
    DpInMem t tbl w v := by
  intro k hk i hi
  have h := b.filled k hk (64+i) (by omega)
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left] at h
  rw [← h]
  exact congrArg t.getMem (congrArg (BitVec.ofNat 64) (by unfold cell; omega))

/-- State at the HT3 narrowing setup, after the second return. -/
structure Done (s t : MachineState) : Prop where
  pc : t.pc = 4372
  link : t.getReg .x1 = 4372
  regs : RegsPreserved clobbered s t
  frame : ∀ a : Word, (a.toNat < 0x10000 ∨ 0x40000 ≤ a.toNat) → t.getMem a = s.getMem a
  ht3 : DpInMem t 0x10000 43 397
  ht0 : DpInMem t 0x28000 54 435
  pad : ∀ i < 42, t.getMem (BitVec.ofNat 64 (147632 + 8 * i)) = 0

/-- Count both tables in the zero-initialized workspace. The first
table ends before the second starts, so its entries and the words
read by the shifted row-10 pointer survive the second call. -/
theorem run (pc : s.pc = 4332)
    (empty : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s.getMem a = 0) :
    ∃ t k c, k ≤ 36154 ∧ c ≤ 36154 ∧ Steps image s k c t ∧ Done s t := by
  obtain ⟨u, k, c, hk, hc, a, firstDone⟩ :=
    build (first_call pc) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun z lo hi => empty z lo (by omega))
  obtain ⟨t, k', c', hk', hc', b, secondDone⟩ :=
    build (second_call firstDone.pc) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun z lo hi => (firstDone.frame z (by omega)).trans (empty z (by omega) (by omega)))
  have small : rowsCost 43 397 11 0 + 12 = 16517 := by decide
  have large : rowsCost 54 435 11 0 + 12 = 19637 := by decide
  rw [small] at hk hc
  rw [large] at hk' hc'
  refine ⟨t, _, _, by omega, by omega, a.trans b, secondDone.pc, secondDone.link,
    firstDone.regs.trans secondDone.regs (fun _ h => h) (fun _ h => h),
    ?_, ?_, secondDone.table, ?_⟩
  · intro z hz
    exact (secondDone.frame z (by omega)).trans (firstDone.frame z (by omega))
  · intro j hj i hi
    refine (secondDone.frame _ ?_).trans (firstDone.table j hj i hi)
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · intro i hi
    have zero := firstDone.filled 10 (by decide) (22 + i) (by omega)
    rw [if_neg (by omega), show cell 0x10000 10 (22 + i) = 147632 + 8 * i by
      unfold cell; omega] at zero
    refine (secondDone.frame _ ?_).trans zero
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega

#print axioms run

end Alias29.U2752.Signer.Counts

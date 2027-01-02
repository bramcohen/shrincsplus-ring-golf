import DigitScanCode

/-! Straight-line parts of the scan and its three branches. Each
segment starts at an offset from the caller's PC. -/

namespace Alias29.U2752.DigitScan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Rank.WordScan
set_option autoImplicit false
set_option maxRecDepth 6000

abbrev initRun.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r15 := (.bin .add (.reg .x8) (.bin .sll (.reg .x13) (.c 3#64))), r18 := (.c 0#64) }, [], []⟩, (.ite .eq (.reg .x16) (.c 0#64) (.c 0x102c#64) (.c 0x1010#64)), .branch, 4, 4⟩
theorem initRun : (symRun {} (code.take 4) 4096#64 4) = some initRun.res := by rfl
abbrev testRun.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x15))
  ⟨⟨{ RegFile.init with r17 := e0 }, [], [.valid ⟨(some (.reg .x15)), 0#64⟩ 8]⟩, (.ite .ltu (.reg .x10) e0 (.c 0x101c#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem testRun : (symRun {} ((code.drop 5).take 2) 4096#64 2) = some testRun.res := by rfl
abbrev skipRun.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x18) (.c 1#64))
  ⟨⟨{ RegFile.init with r10 := (.bin .sub (.reg .x10) (.reg .x17)), r15 := (.bin .add (.reg .x15) (.c 0xfffffffffffffff8#64)), r18 := e0 }, [], []⟩, (.ite .ne e0 (.reg .x16) (.c 0xff4#64) (.c 0x1010#64)), .branch, 4, 4⟩
theorem skipRun : (symRun {} ((code.drop 7).take 4) 4096#64 4) = some skipRun.res := by rfl
abbrev doneRun.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r13 := (.bin .sub (.reg .x13) (.reg .x18)) }, [], []⟩, (.c 0x1004#64), .fuel, 1, 1⟩
theorem doneRun : (symRun {} ((code.drop 12).take 1) 4096#64 1) = some doneRun.res := by rfl
abbrev defaultRun.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r13 := (.bin .sub (.reg .x13) (.reg .x16)), r18 := (.reg .x16) }, [], []⟩, (.c 0x1008#64), .fuel, 2, 2⟩
theorem defaultRun : (symRun {} ((code.drop 11).take 2) 4096#64 2) = some defaultRun.res := by rfl

variable {im : Image} {s u : MachineState} {a k : Nat} {t : Table} {v d r c : W}

def entry (s : MachineState) (k : Nat) :=
  if k = 0 then s.pc + 44#64 else s.pc + 16#64

theorem start (hc : CodeAt im s.pc code) (base : s.getReg .x8 = BitVec.ofNat 64 a)
    (sum : s.getReg .x13 = v) (rank : s.getReg .x10 = r)
    (width : (s.getReg .x16).toNat = k) :
    ∃ u, Steps im s 4 4 u ∧ u.pc = entry s k ∧ Live s u a v 0 r := by
  have sub : CodeAt im s.pc (code.take 4) := by simpa using CodeAt.sub hc 0 4 (by decide)
  have step := symRun_reloc initRun rfl sub s rfl trivial
  have zero : (s.getReg .x16 = 0#64) ↔ k = 0 := by rw [← BitVec.toNat_inj, width]; rfl
  have pc : initRun.res.pc.eval s + (s.pc - 4096#64) = entry s k := by
    simp only [initRun.res, E.eval, CmpOp.eval, beq_iff_eq, zero, entry]
    split <;> exact bv_reloc_eq s.pc _ _ rfl
  rw [pc] at step
  refine ⟨_,step,rfl,⟨⟨SymState.regsPreserved rfl _ _,fun _ => rfl⟩,sum,rank,rfl,?_⟩⟩
  change s.getReg .x8 + (s.getReg .x13 <<< (3 : Nat)) = _
  rw [base,sum,cursor,sub_zero]

/-- Digit above the sum jumps directly to the default. -/
theorem guard (hc : CodeAt im s.pc code) (live : Live s u a v d r)
    (pc : u.pc = s.pc + 16#64) :
    ∃ w, Steps im u 1 1 w ∧ w.pc = (if d ≤ v then s.pc + 20#64 else s.pc + 44#64) ∧
      Live s w a v d r := by
  let dst := if d ≤ v then s.pc + 20#64 else s.pc + 44#64
  have op : fetch im u = some (.base (.BLTU .x13 .x18 28)) :=
    (CodeAt.fetch_at hc 4 0x0126ee63 rfl u pc).trans rfl
  refine ⟨u.setPC dst, .step op ?_ (.refl _), rfl,
    ⟨⟨live.regs,live.mem⟩,live.sum,live.rank,live.digit,live.addr⟩⟩
  simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true,
    live.sum, live.digit, BitVec.ult_eq_decide, decide_eq_true_eq,
    pc, BitVec.add_assoc, dst, BitVec.le_def]
  split_ifs <;> first | rfl | omega

theorem probe (hc : CodeAt im s.pc code) (live : Live s u a v d r)
    (pc : u.pc = s.pc + 20#64) (row : Readable s a t)
    (small : v.toNat < 436) (le : d ≤ v) :
    ∃ w, Steps im u 2 2 w ∧
      w.pc = (if r < branch t v d then s.pc + 48#64 else s.pc + 28#64) ∧
      Live s w a v d r ∧ w.getReg .x17 = branch t v d := by
  obtain ⟨valid, val⟩ := live.bucket row small le
  have sub := CodeAt.sub hc 5 2 (by decide)
  have step := symRun_reloc testRun rfl sub u pc (by
    change accessValid (u.getReg .x15 + 0#64) 8 = true
    rwa [BitVec.add_zero])
  have dst : testRun.res.pc.eval u + (s.pc + 20#64 - 4096#64) =
      if r < branch t v d then s.pc + 48#64 else s.pc + 28#64 := by
    simp only [testRun.res, E.eval, CmpOp.eval, BitVec.ult_eq_decide, decide_eq_true_eq,
      live.rank, val, BitVec.lt_def]
    split <;> exact bv_reloc_off s.pc 20#64 _ _ rfl
  refine ⟨_, step, dst, ⟨live.toFrame.extend rfl rfl,
    live.sum, live.rank, live.digit, live.addr⟩, val⟩

theorem digit_succ (small : d.toNat < 54) : (d+1#64).toNat = d.toNat+1 := by
  rw [BitVec.toNat_add, show (1#64).toNat = 1 by rfl, Nat.mod_eq_of_lt (by omega)]

theorem skip (hc : CodeAt im s.pc code) (live : Live s u a v d r)
    (pc : u.pc = s.pc + 28#64) (count : u.getReg .x17 = c)
    (width : (s.getReg .x16).toNat = d.toNat + (k+1)) (small : d.toNat < 54) :
    ∃ w, Steps im u 4 4 w ∧ w.pc = entry s k ∧ Live s w a v (d+1#64) (r-c) := by
  have step := symRun_reloc skipRun rfl (CodeAt.sub hc 7 4 (by decide)) u pc trivial
  have flag : (d+1#64 ≠ u.getReg .x16) ↔ k ≠ 0 := by
    rw [live.regs .x16 (by decide), Ne, ← BitVec.toNat_inj, width, digit_succ small]
    omega
  have dst : skipRun.res.pc.eval u + (s.pc + 28#64 - 4096#64) = entry s k := by
    simp only [skipRun.res, E.eval, CmpOp.eval, BinOp.eval, bne_iff_ne, live.digit, flag, entry]
    split_ifs <;> first | exact bv_reloc_off s.pc 28#64 _ _ rfl | contradiction
  refine ⟨_, step, dst, ⟨live.toFrame.extend rfl rfl,live.sum,?_,?_,?_⟩⟩
  · change u.getReg .x10 - u.getReg .x17 = _
    rw [live.rank, count]
  · exact congrArg (· + 1#64) live.digit
  · change u.getReg .x15 + 0xfffffffffffffff8#64 = _
    rw [live.addr, cursor_step]

theorem finish (hc : CodeAt im s.pc code) (live : Live s u a v d r)
    (pc : u.pc = s.pc + 48#64) :
    ∃ w, Steps im u 1 1 w ∧ Output s w v (d,r) := by
  have step := symRun_reloc doneRun rfl (CodeAt.sub hc 12 1 (by decide)) u pc trivial
  refine ⟨_, step, ⟨live.toFrame.extend rfl rfl, ?_, live.digit, ?_, live.rank⟩⟩
  · exact bv_reloc_off s.pc 48#64 4100#64 52#64 (by decide)
  · exact congrArg₂ (· - ·) live.sum live.digit

theorem exhaust (hc : CodeAt im s.pc code) (live : Live s u a v d r)
    (pc : u.pc = s.pc + 44#64) :
    ∃ w, Steps im u 2 2 w ∧ Output s w v (s.getReg .x16,r) := by
  have step := symRun_reloc defaultRun rfl (CodeAt.sub hc 11 2 (by decide)) u pc trivial
  have limit := live.regs .x16 (by decide)
  refine ⟨_, step, ⟨live.toFrame.extend rfl rfl, ?_, limit, ?_, live.rank⟩⟩
  · exact bv_reloc_off s.pc 44#64 4104#64 52#64 (by decide)
  · exact congrArg₂ (· - ·) live.sum limit

#print axioms start
#print axioms guard
#print axioms probe
#print axioms skip
#print axioms finish
#print axioms exhaust
end Alias29.U2752.DigitScan

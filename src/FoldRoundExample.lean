import FoldRoundChain

/-! Two unrolled rounds of the last HT3 digit, starting at step 40.
At depths 1 and 0 the current schedule visits slots 7 and 9. All
three node high bits are set for the first packet. The entry state
has the templates and counters already prepared. -/

namespace Alias29.U2752.FoldRound.Example
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 600000

def node (a b : Nat) := BitVec.ofNat 129 (a + b * 2^64 + 2^128)

def plan := scheduled 3 8 17 5 fun k => (node (10+k) 11, node (20+k) 21)

/-- Both pair addresses are formed by ADDI from the base in x9.
The last two instructions switch to halt mode and exit. -/
def image : Image :=
  ⟨[0x1f848513] ++ code ++ [0x28848513] ++ code ++ [0x00100293, 0x73], []⟩

def entry : MachineState where
  pc := 0x1000
  regs
    | .x6 => 1
    | .x7 => 2
    | .x9 => 0x3608
    | .x11 => 64
    | .x12 => 4160
    | .x13 => plan.address.header 40
    | .x16 => 2
    | .x29 => 131
    | .x30 => 0x200000000
    | .x31 => 1
    | _ => 0
  mem w :=
    let pos := w.toNat - 0x3600
    match pos % 72 with
    | 0 => 0x60000000000
    | 16 => 17
    | 40 => BitVec.ofNat 64 (10 + pos / 72)
    | 48 => 11
    | 56 => BitVec.ofNat 64 (20 + pos / 72)
    | 64 => 21
    | _ => 0

theorem initial : Ready plan 40 42 entry := by
  constructor
  · exact ⟨node 1 2, ⟨⟨by decide, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · intro j lo hi
    interval_cases j <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def pc (st : Nat) := BitVec.ofNat 64 (0x1000 + 80*(st-40))

def site : Caller image plan 40 2 0 1 2 (· = entry) (fun _ => False) where
  phase j s := s.pc = pc j ∧ s.getReg .x9 = 0x3608#64
  setup s hs := by subst s; exact .next ⟨initial, rfl, rfl⟩
  select j s _ phase := by
    let off : BitVec 12 := if j.val = 0 then 504 else 648
    let u := execInstrBr s (.ADDI .x10 .x9 off)
    have f : fetch image s = some (.base (.ADDI .x10 .x9 off)) := by
      rw [fetch, phase.1]
      fin_cases j <;> rfl
    have step : Steps image s 1 1 u := .step f rfl (.refl _)
    have upc : u.pc = pc (40+j.val) + 4#64 := by
      change s.pc + 4#64 = _
      rw [phase.1]
    refine .steps step (.next ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩)
    · rw [upc]
      fin_cases j <;> apply CodeAt.of_take <;> decide +kernel
    · change s.getReg .x9 + signExtend12 off = _
      rw [phase.2]
      fin_cases j <;> rfl
    · intro r hr
      have ne : Reg.x10 ≠ r := by rintro rfl; exact (by decide : Reg.x10 ∉ carried) hr
      exact MachineState.getReg_setReg_ne _ _ _ _ ne
    · exact fun _ _ _ _ _ => rfl
    · intro v y out
      constructor
      · rw [out.pc, upc]
        fin_cases j <;> rfl
      · rw [out.regs _ (by decide)]
        exact phase.2
  finish s _ phase := by
    let u := execInstrBr s (.ADDI .x5 .x0 1)
    have f : fetch image s = some (.base (.ADDI .x5 .x0 1)) := by rw [fetch, phase.1]; rfl
    have step : Steps image s 1 1 u := .step f rfl (.refl _)
    have op : fetch image u = some (.base .ECALL) := by
      rw [fetch, show u.pc = s.pc + 4 by rfl, phase.1]
      rfl
    exact .steps step (.stop op rfl)

theorem fits (j : Nat) : plan.index j < 10 := by
  dsimp only [plan, scheduled, Uniform2753.CountScreen.Row.schedule]
  split_ifs
  · decide
  · change 7 + _ % 2 < 10
    omega
  · change _ % 7 < 10
    omega

/-- Two selector cycles, 42 ordinary round cycles and two exit cycles.
The final x10 is a nonzero address, so this is a rejecting test exit. -/
theorem path : Segment image (fun _ => False) entry 2 46 := by
  exact (chain fits (by decide) site).run entry rfl

#print axioms initial
#print axioms site
#print axioms fits
#print axioms path
end Alias29.U2752.FoldRound.Example

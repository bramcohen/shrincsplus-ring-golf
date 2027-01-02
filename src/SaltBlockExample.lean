import SaltBlockSteps
import Alias29RvPath
import InputLayout2752

/-! A worked example of the two HASH prefixes. The instructions here are
a test program for the inherited layout. The actual signer still needs
its own code and entry proofs. -/

namespace Alias29.Contest.SaltWire.Machine.Example
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 500000

/-- Set the HASH pointers, store tag 2, copy the two key words and
four message words with LD/SD, pad with zero and issue the HASH. -/
def seedCode : List (BitVec 32) :=
  [0x00001537, 0x04000593, 0x04050613, 0x00200293, 0x00553023,
   0x00003283, 0x00553423, 0x00803283, 0x00553823,
   0x03003283, 0x00553c23, 0x03803283, 0x02553023,
   0x04003283, 0x02553423, 0x04803283, 0x02553823,
   0x02053c23, 0x00000293, 0x00000073]

/-- Load the first two answer words into x8 and x9, mask x9 to 28 bits,
store tag 3 and start x18 at zero. -/
def setupCode : List (BitVec 32) :=
  [0x00001537, 0x04053403, 0x04853483, 0x02449493,
   0x0244d493, 0x00300293, 0x00553023, 0x00000913]

/-- ADD and SLTU propagate the carry from x8+x18 into x9.
SLLI and SRLI by 36 discard overflow beyond bit 91. -/
def scanCode : List (BitVec 32) :=
  [0x00001537, 0x04000593, 0x04050613, 0x012402b3, 0x00553423, 0x0082b2b3,
   0x005482b3, 0x02429293, 0x0242d293, 0x00553823, 0x00000293, 0x00000073]

abbrev seedBlock.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r10 := (.c 0x1000#64), r11 := (.c 64#64), r12 := (.c 0x1040#64) }, [(⟨none, 0x1038#64⟩, (.c 0#64)), (⟨none, 0x1030#64⟩, (.ld (.c 72#64))), (⟨none, 0x1028#64⟩, (.ld (.c 64#64))), (⟨none, 0x1020#64⟩, (.ld (.c 56#64))), (⟨none, 0x1018#64⟩, (.ld (.c 48#64))), (⟨none, 0x1010#64⟩, (.ld (.c 8#64))), (⟨none, 0x1008#64⟩, (.ld (.c 0#64))), (⟨none, 0x1000#64⟩, (.c 2#64))], []⟩, (.c 0x104c#64), .ecall, 19, 19⟩
theorem seedBlock : (symRun {} seedCode 0x1000 20) = some seedBlock.res := by rfl
abbrev setupBlock.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 3#64), r8 := (.ld (.c 0x1040#64)), r9 := (.bin .srl (.bin .sll (.ld (.c 0x1048#64)) (.c 36#64)) (.c 36#64)), r10 := (.c 0x1000#64), r18 := (.c 0#64) }, [(⟨none, 0x1000#64⟩, (.c 3#64))], []⟩, (.c 0x1070#64), .fuel, 8, 8⟩
theorem setupBlock : (symRun {} setupCode 0x1050 8) = some setupBlock.res := by rfl
abbrev scanBlock.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x8) (.reg .x18))
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r10 := (.c 0x1000#64), r11 := (.c 64#64), r12 := (.c 0x1040#64) }, [(⟨none, 0x1010#64⟩, (.bin .srl (.bin .sll (.bin .add (.reg .x9) (.bin .sltu e0 (.reg .x8))) (.c 36#64)) (.c 36#64))), (⟨none, 0x1008#64⟩, e0)], []⟩, (.c 0x109c#64), .ecall, 11, 11⟩
theorem scanBlock : (symRun {} scanCode 0x1070 12) = some scanBlock.res := by rfl

variable {im : Image} {entry s : MachineState} {h : Hash} {i : Nat}

theorem load (code : CodeAt im 0x1000 seedCode) (pc : entry.pc = 0x1000) :
    let t := seedBlock.res.toState entry
    Call im entry t 19 19 (seed entry) ∧ Header entry t 2 := by
  have words : Packet entry (seedBlock.res.toState entry) 2 (entry.getMem 0) (entry.getMem 8) :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  exact ⟨seed_call (symRun_sound seedBlock code entry pc True.intro)
    ⟨symRun_ecall seedBlock code entry True.intro rfl, rfl, rfl, rfl, rfl⟩ words,
    words.toHeader⟩

/-- Any attempt index, including a low-word carry and a full salt wrap. -/
theorem scan (code : CodeAt im 0x1070 scanCode) (pc : s.pc = 0x1070)
    (header : Header entry s 3) (count : Counter s (h (seed entry)) i) :
    let t := scanBlock.res.toState s
    Call im s t 11 11 (index entry h i) ∧ Header entry t 3 ∧
      Counter t (h (seed entry)) i := by
  have words : Packet entry (scanBlock.res.toState s) 3 (low s) (high s) :=
    ⟨⟨header.first, header.m0, header.m1, header.m2, header.m3, header.pad⟩, rfl, rfl⟩
  exact ⟨scan_call (symRun_sound scanBlock code s pc True.intro)
    ⟨symRun_ecall scanBlock code s True.intro rfl, rfl, rfl, rfl, rfl⟩ count words,
    words.toHeader, ⟨count.lo, count.hi, count.ix⟩⟩

def image : Image := ⟨seedCode ++ setupCode ++ scanCode, []⟩

/-- The 40-instruction prefix runs both calls. Its cost is 38 ordinary
cycles plus 260 cycles for the two one-block queries. -/
def First (entry : MachineState) (h : Hash) : Prop :=
    ∃ t, (∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+40) entry) =
      (evalWithAnswerFn h (Riscv.execute image fuel t)).charge 298 2) ∧
      t.pc = 0x10a0 ∧
      Header entry t 3 ∧ Counter t (h (seed entry)) 0 ∧
      ∀ j < 4, t.getMem (BitVec.ofNat 64 (4160+8*j)) =
        (h (index entry h 0)).extractLsb' (64*j) 64

theorem first (entry : MachineState) (pc : entry.pc = 0x1000) (h : Hash) : First entry h := by
  have pre : CodeAt image 0x1000 seedCode :=
    CodeAt.of_append (pre := []) (post := setupCode ++ scanCode) rfl _ (by decide) (by decide)
  have mid : CodeAt image 0x1050 setupCode :=
    CodeAt.of_append (pre := seedCode) (post := scanCode) rfl _ (by decide) (by decide)
  have post : CodeAt image 0x1070 scanCode :=
    CodeAt.of_append (pre := seedCode ++ setupCode) (post := []) rfl _ (by decide) (by decide)
  obtain ⟨initial, header⟩ := load pre pc
  let a := h (seed entry)
  let u := writeHash (seedBlock.res.toState entry) a
  let v := setupBlock.res.toState u
  have setup : Steps image u 8 8 v := symRun_sound setupBlock mid u rfl True.intro
  have copy := initial.header header a
  have template : Header entry v 3 := ⟨rfl, copy.m0, copy.m1, copy.m2, copy.m3, copy.pad⟩
  have count : Counter v a 0 := ⟨rfl, rfl, rfl⟩
  obtain ⟨second, cache, regs⟩ := scan post (s := v) rfl template count
  let ans := h (index entry h 0)
  refine ⟨_, ?_, rfl, second.header cache ans, ⟨regs.lo, regs.hi, regs.ix⟩, second.answer ans⟩
  intro fuel
  rw [show fuel+40 = fuel+12+8+1+19 by omega, initial.execute h (fuel+12+8)]
  change (evalWithAnswerFn h (Riscv.execute image (fuel+12+8) u)).charge _ _ = _
  rw [setup.execute (fuel+12), evalWithAnswerFn_map, show fuel+12 = fuel+1+11 by omega,
    second.execute h fuel, charge_charge, charge_charge]

theorem fromLoader (kg vf : Image) (sk : SecretKey) (m : Message) (h : Hash) :
    let entry := initialState (submission kg image vf) .sign (sk,m)
    readInputs .sign entry = (sk,m) ∧ First entry h := by
  have init := loaded (kg := kg) (sg := image) (vf := vf) .sign (sk,m)
    (show image.byteSize < MAX_PROGRAM_BYTES by decide)
  exact ⟨init.inputs, first _ init.pc h⟩

#print axioms load
#print axioms scan
#print axioms first
#print axioms fromLoader
end Alias29.Contest.SaltWire.Machine.Example

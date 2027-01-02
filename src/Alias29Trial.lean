import Alias29SymIrAbbrev
import Alias29Hot
namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.SymIr
set_option maxRecDepth 5000
set_option maxHeartbeats 500000
def Ready (s : MachineState) :=
  s.pc = Sign.PC_hot_entry ∧ s.getReg .x1 = 16736256#64 ∧
  s.getReg .x25 = 10782720#64 ∧ s.getReg .x26 = 5265#64 ∧ s.getReg .x27 = 4992#64

abbrev initPC := 0x1144#64
def preload := window packed 81 29
theorem preloadAt : CodeAt Sign.image initPC preload :=
  codeWindow Sign.image initPC packed 3322 81 29 (by simp only [Sign.image, Sign.code, packed]) rfl (by decide) (by decide)
abbrev boot.res : Result :=
  ⟨⟨{ RegFile.init with r1 := (eC 0xff6000), r3 := (.ld (eC 0xfffc70)), r4 := (.ld (eC 0xfffc78)), r5 := (eC 3), r6 := (eC 0xfffc70), r10 := (eC 0x1000), r13 := (.ld (eC 0xfffca8)), r14 := (.ld (eC 0xfffc80)), r15 := (.ld (eC 0xfffc88)), r16 := (.ld (eC 0xfffc90)), r17 := (.ld (eC 0xfffc98)), r24 := (.ld (eC 0xfffca0)), r25 := (eC 0xa48800), r26 := (eC 0x1491), r27 := (eC 0x1380) }, [((mN 0x1038), (eC 0)), ((mN 0x1030), (.ld (eC 72))), ((mN 0x1028), (.ld (eC 64))), ((mN 0x1020), (.ld (eC 56))), ((mN 0x1018), (.ld (eC 48))), ((mN 0x1000), (eC 3))], []⟩, (eC 0x11b8), .endOfCode, 29, 29⟩
theorem boot : (symRun {} preload initPC 30) = some boot.res := by rfl
theorem setup (s : MachineState) (h : s.pc = initPC) :
    Steps Sign.image s 29 29 (boot.res.toState s) ∧ Ready (boot.res.toState s) :=
  ⟨symRun_sound boot preloadAt s h True.intro,rfl,rfl,rfl,rfl,rfl⟩

def beforeHash (s : MachineState) := b0.res.toState s
def response (s : MachineState) (a : BitVec 256) := writeHash (beforeHash s) a

theorem trial (s : MachineState) (hr : Ready s) :
    Steps Sign.image s 11 11 (beforeHash s) ∧
    fetch Sign.image (beforeHash s) = some (.base .ECALL) ∧
    (beforeHash s).getReg .x5 = 0 ∧ hashArgumentsValid (beforeHash s) = true ∧
    (hashInput (beforeHash s)).blocks = 1 ∧
    ∀ a, Fast (response s a) 107 (A1 (response s a)) := by
  obtain ⟨h,h1,h25,h26,h27⟩ := hr
  exact ⟨run0 s h True.intro, call0 s True.intro, rfl,by
    unfold hashArgumentsValid
    rw [show (beforeHash s).getReg .x10 = 4096#64 from rfl,
        show (beforeHash s).getReg .x11 = 64#64 from rfl,
        show (beforeHash s).getReg .x12 = 4160#64 from rfl]
    decide,by
    change ((beforeHash s).getReg .x11).toNat / 64 - 1 + 1 = 1
    rw [show (beforeHash s).getReg .x11 = 64#64 from rfl]
    decide,
    fun a => step1 (response s a) rfl rfl h1 h25 h26 h27⟩
#print axioms trial
#print axioms setup
end Alias29.Images.Hot

import Alias29Hot
namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxRecDepth 5000
set_option maxHeartbeats 500000
def Ready (s : MachineState) :=
  s.pc = Sign.PC_hot_entry ∧ s.getReg .x1 = 16736256#64 ∧
  s.getReg .x25 = 10782720#64 ∧ s.getReg .x26 = 5265#64 ∧ s.getReg .x27 = 4992#64

abbrev initPC := 0x1144#64
def preload := window packed 81 29
theorem preloadAt : CodeAt Sign.image initPC preload :=
  codeWindow Sign.image initPC packed 3322 81 29 (by simp only [Sign.image, Sign.code, packed]) rfl (by decide) (by decide)
abbrev boot.res : Result := eval% ((symRun {} preload initPC 30).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem boot : (symRun {} preload initPC 30) = some boot.res := Eq.refl (some boot.res)
#print axioms boot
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

import Alias29DigestGateSteps

/-! An optional straight-line setup for the six constants. A caller
can do this once before a scan or immediately after the message HASH.
No embedded data is needed. -/
namespace Alias29.U2752.DigestGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 5000

/-- LUI and ADDI set the top digits. SLLI and ADDI append signed
12-bit digits. x21 is twice x20. -/
def init : List (BitVec 32) :=
  [0x01454937, 0x8aa90913, 0x00c91913, 0xe6f90913,                -- x18
   0x00fa19b7, 0xeec98993, 0x00c99993, 0x0f098993,
   0x00c99993, 0xa0198993,                                       -- x19
   0x00004a37, 0x185a0a13, 0x001a1a93,                           -- x20, x21
   0x19c91b37, 0x93bb0b13, 0x00012bb7, 0x7cbb8b93]               -- x22, x23

abbrev setup.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r18 := (.c 0x14538a9e6f#64), r19 := (.c 0xfa0eec0efa01#64), r20 := (.c 0x4185#64), r21 := (.c 0x830a#64), r22 := (.c 0x19c9093b#64), r23 := (.c 0x127cb#64) }, [], []⟩, (.c 0x1044#64), .fuel, 17, 17⟩
theorem setup : (symRun {} init 0x1000#64 17) = some setup.res := by rfl

def prepared (s : MachineState) := setup.res.st.toState s (s.pc + 68#64)
def constants : List Reg := [.x18,.x19,.x20,.x21,.x22,.x23]
def block := init ++ code
def finish (s : MachineState) := result (prepared s)

variable {s : MachineState} {im : Image} {a : BitVec 256}

theorem load (here : CodeAt im s.pc init) :
    Steps im s 17 17 (prepared s) ∧ Constants (prepared s) ∧
    RegsPreserved constants s (prepared s) ∧ ∀ p, (prepared s).getMem p = s.getMem p := by
  have hs := symRun_reloc setup rfl here s rfl True.intro
  have pc : setup.res.pc.eval s + (s.pc - 0x1000#64) = s.pc + 68 := by
    change (0x1000#64 + 68#64) + (s.pc - 0x1000#64) = _
    rw [BitVec.add_comm, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    rfl
  rw [pc] at hs
  exact ⟨hs, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
    SymState.regsPreserved (st := setup.res.st) (by decide) s _,
    SymState.memEq_of_nil (st := setup.res.st) rfl s _⟩

theorem full (here : CodeAt im s.pc block)
    (dst : s.getReg .x12 = 4160) (data : readBuffer s 4160 32 = a) :
    Steps im s 36 54 (finish s) ∧ (finish s).pc = s.pc + 144 ∧
    Parsed a (finish s) ∧ Constants (finish s) ∧
    RegsPreserved (constants ++ clobbered) s (finish s) ∧
    ∀ p, (finish s).getMem p = s.getMem p := by
  have first : CodeAt im s.pc init := by
    have h := CodeAt.sub here 0 17 (by decide)
    rw [show BitVec.ofNat 64 (4*0) = 0#64 from rfl, BitVec.add_zero] at h
    exact h
  have next : CodeAt im (prepared s).pc code := CodeAt.sub here 17 19 (by decide)
  obtain ⟨st, c, saved, keep⟩ := load first
  have read : readBuffer (prepared s) 4160 32 = a := by
    apply (Pack.read_iff _ 4160 4 a (by decide) (by decide)).mpr
    intro i hi
    rw [keep]
    exact (Pack.read_iff _ 4160 4 a (by decide) (by decide)).mp data i hi
  obtain ⟨endSt, pc, out, regs', mem'⟩ := run next
    ((saved .x12 (by decide)).trans dst) read c
  refine ⟨st.trans endSt, ?_, out, ?_, saved.trans regs' (fun r h => List.mem_append_left _ h)
    (fun r h => List.mem_append_right _ h), fun p => (mem' p).trans (keep p)⟩
  · rw [finish, pc, show (prepared s).pc = s.pc + 68 by rfl, BitVec.add_assoc]
    rfl
  · exact ⟨(regs' _ (by decide)).trans c.base, (regs' _ (by decide)).trans c.p,
      (regs' _ (by decide)).trans c.mid, (regs' _ (by decide)).trans c.top,
      (regs' _ (by decide)).trans c.limit, (regs' _ (by decide)).trans c.radix⟩

#print axioms setup
#print axioms load
#print axioms full
end Alias29.U2752.DigestGate

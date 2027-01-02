import Alias29Reloc
import Alias29RvPath
import SaltBlockSteps

/-! A relocatable, single-block verifier digest. The two salt words
are supplied in x8 and x9. The only data reads are the four message
words at 48 through 72. No initial HASH buffer contents are assumed. -/

namespace Alias29.U2752.VerifyDigest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest.SaltWire
set_option maxRecDepth 5000

/-- Set x10, x11 and x12. Write tag 3 and the two salt words.
Copy the message with four LD/SD pairs, pad with zero, set HASH mode. -/
def prep : List (BitVec 32) :=
  [0x00001537, 0x04000593, 0x04050613, 0x00300293, 0x00553023,
   0x00853423, 0x00953823, 0x03003283, 0x00553c23, 0x03803283,
   0x02553023, 0x04003283, 0x02553423, 0x04803283, 0x02553823,
   0x02053c23, 0x00000293]

def code := prep ++ [0x00000073]

abbrev setup.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r10 := (.c 0x1000#64), r11 := (.c 64#64), r12 := (.c 0x1040#64) }, [(⟨none, 0x1038#64⟩, (.c 0#64)), (⟨none, 0x1030#64⟩, (.ld (.c 72#64))), (⟨none, 0x1028#64⟩, (.ld (.c 64#64))), (⟨none, 0x1020#64⟩, (.ld (.c 56#64))), (⟨none, 0x1018#64⟩, (.ld (.c 48#64))), (⟨none, 0x1010#64⟩, (.reg .x9)), (⟨none, 0x1008#64⟩, (.reg .x8)), (⟨none, 0x1000#64⟩, (.c 3#64))], []⟩, (.c 0x1044#64), .fuel, 17, 17⟩
theorem setup : (symRun {} prep 0x1000 17) = some setup.res := by rfl

def atHash (s : MachineState) := setup.res.st.toState s (s.pc + 68)

structure SaltRegs (s : MachineState) (r : Salt) : Prop where
  lo : s.getReg .x8 = BitVec.ofNat 64 r.val
  hi : s.getReg .x9 = BitVec.ofNat 64 (r.val / 2^64)

variable {im : Image} {s : MachineState} {r : Salt}

theorem steps (here : CodeAt im s.pc code) :
    Steps im s 17 17 (atHash s) ∧ Machine.Port im (atHash s) ∧
    Machine.Packet s (atHash s) 3 (s.getReg .x8) (s.getReg .x9) := by
  have sub : CodeAt im s.pc prep := by
    have h := CodeAt.sub here 0 17 (by decide)
    rw [show BitVec.ofNat 64 (4*0) = 0#64 from rfl, BitVec.add_zero] at h
    exact h
  have run := symRun_reloc setup (by decide +kernel) sub s rfl True.intro
  have pc : setup.res.pc.eval s + (s.pc - 0x1000#64) = s.pc + 68 := by
    change (0x1000#64 + 68#64) + (s.pc - 0x1000#64) = _
    rw [BitVec.add_comm, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    rfl
  rw [pc] at run
  have op : fetch im (atHash s) = some (.base .ECALL) :=
    (CodeAt.fetch_at here 17 0x73 rfl (atHash s) rfl).trans rfl
  exact ⟨run, ⟨op, rfl, rfl, rfl, rfl⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩⟩

theorem call (here : CodeAt im s.pc code) (regs : SaltRegs s r) :
    Machine.Call im s (atHash s) 17 17 (message s r) := by
  obtain ⟨run, port, packet⟩ := steps here
  rw [regs.lo, regs.hi] at packet
  exact Machine.packet_call run port packet

theorem saved (s : MachineState) (i : Reg)
    (h : i ∉ [.x5, .x10, .x11, .x12]) : (atHash s).getReg i = s.getReg i := by
  cases i <;> first | rfl | exact absurd (by decide) h

theorem frame (s : MachineState) (p : Word) (outside : p.toNat < 4096 ∨ 4160 ≤ p.toNat) :
    (atHash s).getMem p = s.getMem p := by
  apply memEval_frame
  simp only [setup.res, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> intro e <;> rw [e] at outside <;>
    simp only [Addr.eval] at outside <;> exact absurd outside (by decide)

#print axioms setup
#print axioms steps
#print axioms call
#print axioms saved
#print axioms frame
end Alias29.U2752.VerifyDigest

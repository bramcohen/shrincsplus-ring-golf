import VerifyDigestSteps
import Uniform2752LoopTape
import InputLayout2752
import OutputStores2752

/-! Connect a fresh verifier input to the typed tag-3 query. Only the
input words have to survive the caller's salt extraction. All memory
outside [4096,4192) survives the digest, including the supplied key
and the entire signature. -/

namespace Alias29.U2752.VerifyDigest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest.SaltWire
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)

structure Ready (im : Image) (input : Input size .verify) (r : Salt) (s : MachineState) : Prop where
  here : CodeAt im s.pc code
  regs : SaltRegs s r
  inputs : readInputs .verify s = input

variable {im : Image} {s t : MachineState} {r : Salt} {input : Input size .verify}

/-- Equality of the verifier input words suffices for typed readback. -/
theorem retain (initial : readInputs .verify s = input)
    (keep : ∀ p : Word, 32 ≤ p.toNat → p.toNat < 2832 → t.getMem p = s.getMem p) :
    readInputs .verify t = input := by
  have same (base n : ℕ) (align : base % 8 = 0) (lo : 32 ≤ base) (hi : base + 8*n ≤ 2832) :
      readBuffer t base (8*n) = readBuffer s base (8*n) := by
    have room := hi.trans (by decide : 2832 ≤ MEMORY_BYTES)
    apply (Pack.read_iff t base n _ align room).mpr
    intro j hj
    have addr : (Pack.addr base j).toNat = base + 8*j := by
      rw [Pack.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [keep _ (by rw [addr]; omega) (by rw [addr]; omega)]
    exact (Pack.read_iff s base n _ align room).mp rfl j hj
  have sig := same 80 344 (by decide) (by decide) (by decide)
  rw [show 8 * 344 = 2752 by decide] at sig
  rw [← initial]
  exact Prod.ext (same 48 4 (by decide) (by decide) (by decide))
    (Prod.ext (same 32 2 (by decide) (by decide) (by decide)) sig)

theorem Ready.of_initial (kg sg : Image) (input : Input size .verify)
    (fits : im.byteSize < MAX_PROGRAM_BYTES) (here : CodeAt im s.pc code)
    (regs : SaltRegs s r)
    (keep : ∀ p : Word, 32 ≤ p.toNat → p.toNat < 2832 →
      s.getMem p = (initialState (submission kg sg im) .verify input).getMem p) :
    Ready im input r s :=
  ⟨here, regs, retain (loaded (kg := kg) (sg := sg) (vf := im) .verify input fits).inputs keep⟩

theorem Ready.call (ready : Ready im input r s) :
    Machine.Call im s (atHash s) 17 17 (msg r input.1) := by
  have data := congrArg (fun i : Input size .verify => i.1) ready.inputs
  change readBuffer s 48 32 = input.1 at data
  have words : Uniform2752.Loop.Loaded s input.1 :=
    (Pack.read_iff s 48 4 input.1 (by decide) (by decide)).mp data
  rw [Uniform2752.Loop.message_eq words]
  exact VerifyDigest.call ready.here ready.regs

def after (s : MachineState) (a : BitVec 256) := writeHash (atHash s) a

structure Post (input : Input size .verify) (s : MachineState) (a : BitVec 256)
    (u : MachineState) : Prop where
  pc : u.pc = s.pc + 72
  dst : u.getReg .x12 = 4160
  digest : readBuffer u 4160 32 = a
  inputs : readInputs .verify u = input
  mem : ∀ p : Word, p.toNat < 4096 ∨ 4192 ≤ p.toNat → u.getMem p = s.getMem p
  regs : ∀ i, i ∉ [.x5, .x10, .x11, .x12] → u.getReg i = s.getReg i

theorem Ready.post (ready : Ready im input r s) (a : BitVec 256) :
    Post input s a (after s a) := by
  have outside (p : Word) (hp : p.toNat < 4096 ∨ 4192 ≤ p.toNat) :
      (after s a).getMem p = s.getMem p := by
    rw [after, writeHash, ready.call.dst]
    simp only [MachineState.getMem_setPC, MachineState.writeWords]
    rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hp (by decide)),
      MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hp (by decide)),
      MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hp (by decide)),
      MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hp (by decide))]
    exact frame s p (by omega)
  refine ⟨?_, ready.call.dst, ?_, retain ready.inputs (fun p _ h => outside p (by omega)),
    outside, saved s⟩
  · change s.pc + 68 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  · exact (Pack.read_iff _ 4160 4 a (by decide) (by decide)).mpr (ready.call.answer a)

#print axioms retain
#print axioms Ready.of_initial
#print axioms Ready.call
#print axioms Ready.post
end Alias29.U2752.VerifyDigest

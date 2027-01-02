import SignPackValid
import SignPackWire

/-! Execute the final signer's pack call from any typed signature
stored as the 180 guest triples and recover that same signature. -/
namespace Alias29.U2752.Signer.PackCodec
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open PackValue (inputs fields_valid)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 25000

variable {s : MachineState} {k : Fin 4} {sig : Wire.Sig2752 k}

/-- Profile and source triples are the only memory hypotheses. The
signer chooses the same terminal state and charges for every hash
function, independently of surplus fuel. -/
theorem run (pc : s.pc = 0x74a4) (base : s.getReg .x2 = 0x18d0)
    (prof : s.getMem 0x1900 = BitVec.ofNat 64 k.val) (eq : inputs s.mem = Wire.fields sig) :
    ∃ t c, c ≤ 80441 ∧ readBuffer t 80 2752 = Wire.pack sig ∧
      Wire.unpack k (readBuffer t 80 2752) = some sig ∧
      ∀ (h : Hash) (fuel : Nat), evalWithAnswerFn h (Riscv.execute image (fuel+80441) s) =
        ⟨.success, t, c, 0⟩ := by
  obtain ⟨t,c,bound,enc,halt⟩ := PackValid.run pc base prof (fields_valid eq)
  have bytes := enc.wire prof eq
  exact ⟨_,_,bound,bytes,by rw [bytes]; exact Wire.unpack_pack sig,halt⟩

theorem execute (pc : s.pc = 0x74a4) (base : s.getReg .x2 = 0x18d0)
    (prof : s.getMem 0x1900 = BitVec.ofNat 64 k.val) (eq : inputs s.mem = Wire.fields sig)
    (h : Hash) (fuel : Nat) (enough : 80441 ≤ fuel) :
    let r := evalWithAnswerFn h (Riscv.execute image fuel s)
    r.exit = .success ∧ r.cycles ≤ 80441 ∧ r.compressions = 0 ∧
      readBuffer r.state 80 2752 = Wire.pack sig ∧
      Wire.unpack k (readBuffer r.state 80 2752) = some sig := by
  obtain ⟨t,c,bound,bytes,decoded,halt⟩ := run pc base prof eq
  rw [show fuel = fuel-80441+80441 by omega, halt]
  exact ⟨rfl,bound,rfl,bytes,decoded⟩

end Alias29.U2752.Signer.PackCodec

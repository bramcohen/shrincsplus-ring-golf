import KeygenHandoffUntouched

/-! Statement and proofs; built by the lead before landing.

Every frame other than 256 and 512 still has its initial pointers, limits, counts and cursor at the h-free keygen handoff. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
open TopBatch (read w)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem Handoff0.frameFields {sk : SecretKey} {s : MachineState} (a : Handoff0 sk s) (j : Nat)
    (lo : 1 ≤ j) (hi : j < 824) (parent : j ≠ 256) (tip : j ≠ 512) :
    HT3.Frames.Fields j s := by
  obtain ⟨u,v,heap,keep⟩ := a.untouched
  have pos (off : Word) (bound : off.toNat < 64) :
      (HT3.Frames.addr j + off).toNat = 0x92000 + 64*j + off.toNat := by
    rw [BitVec.toNat_add,HT3.Frames.addr_nat (by omega),Nat.mod_eq_of_lt (by omega)]
  have mem (q : Word) (low : 0x92000 + 64*j ≤ q.toNat) (high : q.toNat < 0x92040 + 64*j) :
      s.getMem q = v.getMem q := by
    apply keep q (by omega) (by omega)
    · intro eq
      rw [eq] at low high
      change _ ≤ 0x9a000 at low
      change 0x9a000 < _ at high
      omega
    · intro eq
      rw [eq] at low high
      change _ ≤ 0x96018 at low
      change 0x96018 < _ at high
      omega
  have word (off : Word) (bound : off.toNat < 64) :
      s.getWord32 (HT3.Frames.addr j + off) = v.getWord32 (HT3.Frames.addr j + off) := by
    unfold MachineState.getWord32
    rw [mem _ (by rw [alignToDword_toNat,pos off bound]; omega)
      (by rw [alignToDword_toNat,pos off bound]; omega)]
  have fixed : (32 : Word).toNat = 32 := by decide
  have hdr := mem (HT3.Frames.addr j + 32) (by rw [pos _ (by decide)]; omega)
    (by rw [pos _ (by decide)]; omega)
  cases heap.readback j lo hi
  constructor <;> first | (rw [word _ (by decide)]; assumption) | (rw [hdr]; assumption)

#print axioms Handoff0.frameFields
end Alias29.U2752.KeygenPath

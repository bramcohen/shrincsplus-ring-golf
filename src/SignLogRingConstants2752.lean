import SignLogRingBank2752
import SignLogOwnerDecode2752

/-! Read the same decoder constants after the paid preamble. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.Images.Fields (Reads Bank radix)
open Stores.Menu (High loaded_bank loaded_radix)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

structure FieldConstants (s : MachineState) : Prop where
  alphabet : Bank s
  divisor : s.getMem 16776328 = radix

variable {s t : MachineState}

private theorem move_reads {a n b : ℕ} (read : Reads s a n b) (same : High s t)
    (lo : 0xff6000 ≤ b) (hi : b + 2*n < 2^64) : Reads t a n b := by
  intro i lim
  refine Eq.trans ?_ (read i lim)
  unfold MachineState.getHalfword
  rw [same]
  rw [alignToDword_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem FieldConstants.keep (c : FieldConstants s) (same : High s t) : FieldConstants t :=
  ⟨⟨move_reads c.alphabet.top same (by decide) (by decide),
    move_reads c.alphabet.second same (by decide) (by decide),
    move_reads c.alphabet.middle same (by decide) (by decide),
    move_reads c.alphabet.last same (by decide) (by decide),
    move_reads c.alphabet.guard same (by decide) (by decide)⟩,
    (same 16776328 (by decide)).trans c.divisor⟩

theorem FieldConstants.initial (input : ShrincsGolf.Input images2752.sizes .sign) :
    FieldConstants (initialState images2752 .sign input) :=
  ⟨loaded_bank input,loaded_radix input⟩

#print axioms move_reads
#print axioms FieldConstants.keep
#print axioms FieldConstants.initial
end Alias29.U2752.SignerLog.Scan.TargetStages

import Alias29PkArithmetic

/-! Sixteen bytes of public key from the last four-word answer.
The exceptional all-ones pair represents zero. Fold its correction
into the residue addition, so the instruction path is independent
of the answer. -/

namespace Alias29.U2752.RootPack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Startup Alias29.Images.Pk

def delta (a b c : Word) : Word :=
  (if ((a &&& b) + 1#64).ult 1#64 then 1 else 0) + c

/-- AND, ADDI and SLTIU give a correction of one exactly on the
noncanonical representative. The low-word addition then carries
into an all-ones high word, giving the required high word of zero. -/
theorem corrected (p : Node × Node) (z : BitVec 256) (a b : Word)
    (h : if (a &&& b) + 1#64 = 0#64 then rootFold z.toNat = 0
         else a.toNat + 2^64*b.toNat = rootFold z.toNat) :
    let d := delta a b (BitVec.ofNat 64 (pkSumOf p.1 p.2))
    a + d = (pkRootOf p z).extractLsb' 0 64 ∧
    b + carry a d = (pkRootOf p z).extractLsb' 64 64 := by
  intro d
  have zero (x : Word) : x.ult 1#64 = true ↔ x = 0#64 := by
    rw [bv_ult_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
    change x.toNat < 1 ↔ x.toNat = 0
    omega
  by_cases eq : (a &&& b) + 1#64 = 0#64
  · rw [if_pos eq] at h
    have full := (test_max a b).mp eq
    have size := pkSumOf_lt p.1 p.2
    have pk : (pkRootOf p z).toNat = pkSumOf p.1 p.2 := by
      rw [pkRootOf_nat, ← rootFold_eq _ z.isLt, h, Nat.add_zero]
    have dd : d.toNat = 1 + pkSumOf p.1 p.2 := by
      unfold d
      rw [delta, if_pos ((zero _).mpr eq), BitVec.toNat_add,
        bv_ofNat_toNat_of_lt (size.trans (by decide)),
        show (1 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have := a.isLt
    have := b.isLt
    have inc : carry a d = 1 := by
      rw [carry, if_pos]
      rw [bv_ult_eq, decide_eq_true_eq, BitVec.toNat_add]
      omega
    rw [inc]
    have : (1 : Word).toNat = 1 := rfl
    constructor <;> apply BitVec.eq_of_toNat_eq <;>
      rw [BitVec.toNat_add, BitVec.extractLsb'_toNat, pk, Nat.shiftRight_eq_div_pow] <;>
      omega
  · rw [if_neg eq] at h
    simpa only [d, delta, zero, if_neg eq, zero_add] using pack_last p z a b h

#print axioms corrected
end Alias29.U2752.RootPack

import SignLogSlice2752

/-! See docs/reduction/SignLogHT3AbstractRoot2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Return
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog.Scan.PathWindow (pad slice)
set_option autoImplicit false

def suffix (im : Image) (p : Word) := im.code.drop (pad p)
def window (im : Image) (p : Word) := slice p (suffix im p)

variable {im : Image} {p q : Word} {xs : List (BitVec 32)}

theorem window_code (lo : p.toNat ≤ q.toNat) (code : CodeAt im q xs) :
    CodeAt (window im p) q xs := by
  obtain ⟨a,b,c,d⟩ := code
  refine ⟨a,b,c,?_⟩
  have le : pad p ≤ pad q := by unfold pad; omega
  change xs <+: (List.replicate (pad p) (0 : BitVec 32) ++ suffix im p).drop (pad q)
  have eq := Nat.add_sub_of_le le
  conv =>
    rhs
    rw [← eq,← List.drop_drop]
    rw [show (List.replicate (pad p) (0 : BitVec 32) ++ suffix im p).drop (pad p) =
      suffix im p by simp]
    rw [suffix,List.drop_drop,eq]
  exact d

theorem suffix_at (a : 0x1000 ≤ p.toNat) (b : p.toNat % 4 = 0)
    (size : p.toNat + 4 * im.code.length < 2^64) :
    CodeAt im p (suffix im p) := by
  refine ⟨a,b,?_,List.prefix_refl _⟩
  rw [suffix,List.length_drop]
  omega

#print axioms window_code
#print axioms suffix_at
end Alias29.U2752.SignerLog.HT3Return

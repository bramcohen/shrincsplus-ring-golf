import SignLogCapChildChains2752

/-! See docs/reduction/SignLogCapChildMenu2752.md, "Cache and packet". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.MenuMiss (Frame menu degree header nonce table w row)
set_option autoImplicit false

def Frozen (entry s : MachineState) :=
  ∀ z : Word, z.toNat < 0x1928 ∨ (0x44000 ≤ z.toNat ∧ z.toNat < 0x48000) ∨
    0x800000 ≤ z.toNat → s.getMem z = entry.getMem z

namespace Frozen
variable {entry s t : MachineState} {o i k j : Nat}

theorem move (f : Frozen entry s) (mem : Frame o s t) (ho : o < 64) : Frozen entry t := by
  intro z hz
  refine (mem z ?_).trans (f z hz)
  unfold Signer.MenuMiss.Safe menu
  omega

theorem degree_eq (f : Frozen entry s) (j : Nat) : degree s j = degree entry j := by
  rw [degree,degree,f _ (.inl (by decide))]

theorem header_eq (f : Frozen entry s) : header s = header entry := by
  rw [header,header,f _ (.inl (by decide))]

theorem nonce_eq (f : Frozen entry s) (hk : k < 25) (hj : j < 2) :
    nonce s k j = nonce entry k j := by
  rw [nonce,MachineState.getByte,f]
  · rfl
  right; right
  simp only [alignToDword_toNat,table,w,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem rows (f : Frozen entry s) (ho : o < 64) (hi : i < 2) (hj : j < 2) :
    Signer.MenuChain.load s (row o i j) = Signer.MenuChain.load entry (row o i j) ∧
    Signer.MenuChain.load s (row o i j + 32) =
      Signer.MenuChain.load entry (row o i j + 32) := by
  have word (r : Word) (hr : r.toNat ≤ 48) :
      s.getMem (row o i j + r) = entry.getMem (row o i j + r) := by
    apply f
    right; left
    simp only [row,w,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have zero : s.getMem (row o i j) = entry.getMem (row o i j) := by
    simpa using word 0 (by decide)
  unfold Signer.MenuChain.load
  constructor
  · rw [zero,word 8 (by decide),word 16 (by decide)]
  · rw [BitVec.add_assoc,BitVec.add_assoc,word 32 (by decide),word (32+8) (by decide),
      word (32+16) (by decide)]

end Frozen
end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert

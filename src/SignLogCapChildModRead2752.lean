import SignLogCapChildReadback2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Which lists are being executed". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (divisor Fits)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (mods)
open Heap (rowModulus)
open TopSeek (word)
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {j i m : Nat} {h : Height} {s t : MachineState}

def parentMod (h : Height) (j : Nat) := rowModulus (moduli h) 1 (j/2)

private theorem rowMember (ms : List Nat) (i j : Nat) :
    rowModulus ms i j = 0 ∨ rowModulus ms i j ∈ ms := by
  induction ms generalizing i with
  | nil => exact .inl rfl
  | cons m ms ih =>
    rw [rowModulus]
    split
    · exact .inr (List.mem_cons_self ..)
    · exact (ih (2*i)).imp_right (List.mem_cons_of_mem _)

private theorem rowSmall (h : Height) (j : Nat) :
    rowModulus (moduli h) 1 j < 2^32 := by
  rcases rowMember (moduli h) 1 j with e|e
  · rw [e]; decide
  generalize rowModulus (moduli h) 1 j = m at *
  cases h <;> simp only [moduli,List.mem_cons,List.not_mem_nil,or_false] at e <;> omega

theorem Ready.modWord (a : Ready h s t) (lo : 1 ≤ j) (hi : j < h.count) :
    word t (framePtr j) 12 = divisor (rowModulus (moduli h) 1 j) := by
  have eq := (a.innerAt j lo hi).modulus
  have bound := rowSmall h j
  apply BitVec.eq_of_toNat_eq
  change ((rd t j 8#64 1).zeroExtend 64).toNat = _
  rw [eq,BitVec.zeroExtend,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth_of_le (by decide),
    BitVec.toNat_setWidth,atByte,divisor,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
      (show rowModulus (moduli h) 1 j < 2^64 by omega),Nat.mod_eq_of_lt bound]

theorem Ready.modMember (a : Ready h s t) (lo : 2 ≤ j) (hi : j < 2*h.count) :
    parentMod h j ∈ mods h.value.toNat := by
  have low : 1 ≤ j/2 := by omega
  have high : j/2 < h.count := by omega
  obtain ⟨m,fit,eq⟩ := a.inventory.moduli _ low high
  rw [a.modWord low high] at eq
  have small := rowSmall h (j/2)
  have pos := fit.1
  have bound := fit.2.1
  have nat := congrArg BitVec.toNat eq
  rw [divisor,divisor,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at nat
  have ms : moduli h = mods h.value.toNat ++ [0] := by cases h <;> rfl
  unfold parentMod
  rcases rowMember (moduli h) 1 (j/2) with e|e
  · omega
  have mem : rowModulus (moduli h) 1 (j/2) ∈ mods h.value.toNat ++ [0] := by rw [← ms]; exact e
  rw [List.mem_append,List.mem_singleton] at mem
  exact mem.resolve_right (by omega)

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows

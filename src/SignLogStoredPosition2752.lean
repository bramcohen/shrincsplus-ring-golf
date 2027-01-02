import SignLogHT3Path2752
import SignLogAppend2752

/-! The decoder's packed word and the two keys read by the append handlers.
The word at 4320 is the only decoder output the handlers need. -/
namespace Alias29.U2752.SignerLog.Keys
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan.Stores (Decoded packCoords)
open Uniform2752.Digest (Place)
open Uniform2752.Loop (History)
set_option autoImplicit false

private theorem shift_word (x k : ℕ) :
    BitVec.ofNat 64 (x <<< k) = BitVec.ofNat 64 x <<< k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_mul_mod]

private theorem reverse_or (a b c d : Word) :
    a ||| b ||| c ||| d = d ||| c ||| b ||| a := by
  rw [BitVec.or_comm (a ||| b ||| c) d, BitVec.or_comm (a ||| b) c, BitVec.or_comm a b,
    ← BitVec.or_assoc, ← BitVec.or_assoc]

/-- The decoder packs low coordinate first. The log check builds the
same position in the reverse order. -/
theorem packCoords_eq (p : Place) :
    packCoords (BitVec.ofNat 64 p.1.val) (BitVec.ofNat 64 p.2.1.val)
      (BitVec.ofNat 64 p.2.2.1.val) (BitVec.ofNat 64 p.2.2.2.val) = BitVec.ofNat 64 (pos p) := by
  unfold packCoords pos
  have column : p.2.1.val < 1024 := lt_trans p.2.1.isLt (by decide)
  rw [← pos_or _ _ _ _ p.1.isLt column p.2.2.1.isLt]
  simp only [BitVec.ofNat_or, shift_word]
  exact reverse_or _ _ _ _

variable {s t : MachineState} {p : Place} {fs : History Place}

/-- This form also accepts a packed equality carried through a tree walk. -/
theorem stored_position (packed : s.getMem 4320 =
    packCoords (BitVec.ofNat 64 p.1.val) (BitVec.ofNat 64 p.2.1.val)
      (BitVec.ofNat 64 p.2.2.1.val) (BitVec.ofNat 64 p.2.2.2.val)) :
    (s.getMem 4320).toNat = pos p := by
  rw [packed, packCoords_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := pos_lt p; omega)]

/-- The saved-position condition for first and owner failures needs
only the decoder's word at 4320, even when the other fields change. -/
theorem decoded_position (decoded : Decoded s p) (keep : t.getMem 4320 = s.getMem 4320) :
    (t.getMem 4320).toNat = pos p :=
  stored_position (keep.trans decoded.packed)

/-- At the HT2 call the checked HT3 walk has already preserved the word. -/
theorem ht2_position {entry start : MachineState} {h : Hash} {n k : ℕ} {a : BitVec 256}
    (hit : Signer.Scan.AttachedEntry entry h start s n k a p)
    (walk : Signer.Scan.HT3.Output p.2.2.2.val s t) : (t.getMem 4320).toNat = pos p :=
  stored_position (Scan.ht3_saved hit walk).1

/-- The address in both loads is x2 − 2032. Only this word must
survive from the state described by the decoder. -/
theorem append_input (decoded : Decoded s p) (keep : t.getMem 4320 = s.getMem 4320)
    (base : t.getReg .x2 = 0x18d0) :
    accessValid (t.getReg .x2 + 0xFFFFFFFFFFFFF810#64) 8 = true ∧
      (t.getMem (t.getReg .x2 + 0xFFFFFFFFFFFFF810#64)).toNat = pos p := by
  rw [base, show (0x18d0 : Word) + 0xFFFFFFFFFFFFF810#64 = 4320 from rfl]
  exact ⟨by decide, decoded_position decoded keep⟩

/-- The 13-step handler records the branch of the decoded point in the new slot. -/
theorem decoded_branch (decoded : Decoded s p) (keep : t.getMem 4320 = s.getMem 4320)
    (base : t.getReg .x2 = 0x18d0) (pc : t.pc = 0x8cd8)
    (inv : LogInv fs t) (room : (keys fs).length < 26) :
    ∃ u, Steps image t 13 13 u ∧ Log.Appended t u (BitVec.ofNat 64 (branch p)) ∧
      LogInv ((p,.first) :: fs) u := by
  obtain ⟨valid,point⟩ := append_input decoded keep base
  obtain ⟨u,steps,app⟩ := Log.branch t pc (small_count inv) valid
  rw [branch_point _ p point] at app
  have updated := inv_append inv room (by have := pos_lt p; unfold branch; omega) app
  rw [← keys_first] at updated
  exact ⟨u,steps,app,updated.inv⟩

/-- All three owner rows reach the same 12-step handler. -/
theorem decoded_owner (decoded : Decoded s p) (keep : t.getMem 4320 = s.getMem 4320)
    (base : t.getReg .x2 = 0x18d0) (pc : t.pc = 0x8ce8)
    (inv : LogInv fs t) (room : (keys fs).length < 26) :
    ∃ u, Steps image t 12 12 u ∧ Log.Appended t u (BitVec.ofNat 64 (leaf p)) ∧
      LogInv ((p,.owner) :: fs) u := by
  obtain ⟨valid,point⟩ := append_input decoded keep base
  obtain ⟨u,steps,app⟩ := Log.owner t pc (small_count inv) valid
  rw [leaf_point _ p point] at app
  have updated := inv_append inv room (by have := pos_lt p; unfold leaf; omega) app
  rw [← keys_owner] at updated
  exact ⟨u,steps,app,updated.inv⟩

#print axioms packCoords_eq
#print axioms stored_position
#print axioms decoded_position
#print axioms ht2_position
#print axioms append_input
#print axioms decoded_branch
#print axioms decoded_owner
end Alias29.U2752.SignerLog.Keys

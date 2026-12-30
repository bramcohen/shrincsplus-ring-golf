import SignLogOwnerOmitted2752

/-! Read only the common opening payloads. The physical nonce bound
already forces the two otherwise unobserved upper limbs to vanish. -/
namespace Alias29.U2752.Signer.Scan.OwnerFinish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open OwnerCodec (tip)
open Reveal.Opening (Row half quarter record)
open Reveal (lowerValue)
open PackValue (triple)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1400000

theorem nonce_words (x y z : Word)
    (small : (x ++ (y ++ z)).toNat < 5) : x = 0 ∧ y = 0 := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt (y ++ z).isLt,
    Nat.shiftLeft_eq,BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt z.isLt, Nat.shiftLeft_eq] at small
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    rw [show (0 : Word).toNat = 0 from rfl] <;> omega
#print axioms nonce_words

structure OpeningReads (u v : MachineState) (a b : BitVec 256) : Prop where
  first : record v (Row.half.sibling v (v.getReg .x17)) =
    record u (Row.half.sibling u (u.getReg .x17))
  second : record v (Row.quarter.sibling v (half v)) =
    record u (Row.quarter.sibling u (half u))
  nonce : v.getWord32 (quarter v + 48) = u.getWord32 (quarter u + 48)
  marks : ∀ i : Fin 21, lowerValue v (winningMark b i) = lowerValue u (winningMark a i)

variable {s t : MachineState} {r j : ℕ} {ps qs : Lower.Pairs} {a b : BitVec 256}

theorem Ranges.nonce_zero (ok : Ranges (input r ps s a)) :
    (tip r ps s).getMem 0x70d00 = 0 ∧ (tip r ps s).getMem 0x70cf8 = 0 := by
  have v := ok.ringNonce
  unfold input at v
  rw [expected, dif_neg (by omega), OwnerCodec.replacement, if_neg (by omega),
    if_neg (by omega), if_pos rfl] at v
  exact nonce_words ((tip r ps s).getMem 0x70d00) ((tip r ps s).getMem 0x70cf8)
    (((tip r ps s).getWord32 (quarter (tip r ps s)+48)).zeroExtend 64) v

theorem OpeningReads.ranges (reads : OpeningReads (tip r ps s) (tip j qs t) a b)
    (zero : Omitted t) (ok : Ranges (input r ps s a))
    (fixed : ∀ i, i < 48 → i ≠ 2 → i ≠ 3 → triple t.mem i = triple s.mem i) :
    Ranges (input j qs t b) := by
  apply zero.ranges ok fixed
  intro i _
  rw [expected, expected]
  by_cases mark : 48 ≤ i ∧ i < 69
  · rw [dif_pos mark, dif_pos mark, reads.marks]
  have upper : (tip j qs t).getMem 0x70d00 = 0 := zero 0x70d00 (by decide) (by decide)
  have middle : (tip j qs t).getMem 0x70cf8 = 0 := zero 0x70cf8 (by decide) (by decide)
  simp only [dif_neg mark, OwnerCodec.replacement, if_neg mark, reads.first, reads.second,
    reads.nonce, upper, middle, ok.nonce_zero.1, ok.nonce_zero.2]

#print axioms Ranges.nonce_zero
#print axioms OpeningReads.ranges
end Alias29.U2752.Signer.Scan.OwnerFinish

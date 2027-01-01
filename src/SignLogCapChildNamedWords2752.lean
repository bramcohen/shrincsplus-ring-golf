import Alias29Query

/-! See docs/reduction/SignLogCapChildNamedPackets2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
open ShrincsGolf
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)
set_option exponentiation.threshold 600
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000


def packed (f : Nat → BitVec 64) :=
  (f 0).toNat + (f 1).toNat*2^64 + (f 2).toNat*2^128 + (f 3).toNat*2^192 +
  (f 4).toNat*2^256 + (f 5).toNat*2^320 + (f 6).toNat*2^384 + (f 7).toNat*2^448

theorem numberOf (f : Nat → BitVec 64) : (packWords 8 f).toNat = packed f := by
  rw [packWords_toNat]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.mul_zero,pow_zero,
    Nat.mul_one,Nat.zero_add,packed]

theorem byNumber (q r : Query) (h : q.1 = r.1) (eq : q.2.toNat = r.2.toNat) :
    q = r := by
  obtain ⟨i,a⟩ := q
  obtain ⟨j,b⟩ := r
  change i = j at h
  subst j
  have same : a = b := BitVec.eq_of_toNat_eq eq
  rw [same]

theorem numberBlocks (n : Nat) (h : 1 ≤ n) (f : Nat → BitVec 64) :
    (mkQuery n h f).2.toNat = (packWords (8*n) f).toNat := by
  simp [mkQuery]

theorem mkNumber (f : Nat → BitVec 64) : (mkQuery 1 (by decide) f).2.toNat = packed f :=
  (numberBlocks 1 (by decide) f).trans (numberOf f)

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
end

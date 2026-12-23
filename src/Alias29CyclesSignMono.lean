import Alias29Cycles
namespace Alias29.Cycles

/-! UNTESTED. `sign n k = 130*(once+n+k*attempt)+onceAux+n*120+k*attemptAux` is monotone in the attempt
count `n` and the round count `k`; in particular the cycle envelope at `n = 2^25` is at most that at
`n = 2^26`. Resource bound only; no machine execution is involved. -/

theorem sign_mono {n m k l : Nat} (hn : n ≤ m) (hk : k ≤ l) : sign n k ≤ sign m l := by
  unfold sign
  have a := Nat.mul_le_mul_right attempt hk
  have b := Nat.mul_le_mul_right attemptAux hk
  omega

theorem sign_short_le_long (k : Nat) : sign (2^25) k ≤ sign (2^26) k :=
  sign_mono (by omega) (Nat.le_refl _)

theorem sign_short_26 : sign (2^25) 26 ≤ sign (2^26) 26 := sign_short_le_long 26

#print axioms sign_mono
#print axioms sign_short_le_long
#print axioms sign_short_26
end Alias29.Cycles

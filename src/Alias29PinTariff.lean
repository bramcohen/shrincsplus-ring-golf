import Alias29PinSite
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Paired
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
def minimumAge (r : ℕ) := if r=1 then 10 else if r=2 then 9 else 8
def firstCharge (r earliest latest : ℕ) :=
  if latest < minimumAge r then 0 else 2^(11-max earliest (minimumAge r))
theorem minAgeBound {a w : Path} {s i r j k : ℕ} {x : ℤ} {rev m : Bool}
    (hs : s ≤ i) (rel : Released a w s r) (ok : Available r k m)
    (hit : FrameOf.marker ⟨Sibling w i,rev⟩ (unitTape a) (i+1) j x ()) :
    minimumAge r ≤ i+1-s+j := by
  have l := limits hs rel hit
  have rr := ok.1
  unfold minimumAge
  split_ifs <;> omega
theorem firstBound {n r low high : ℕ} (a : minimumAge r ≤ n) (l : low ≤ n) (h : n ≤ high) :
    siteRate n ≤ (firstCharge r low high:ℚ)/2048 := by
  have u : 8 ≤ minimumAge r := by unfold minimumAge;split_ifs <;> decide
  have v : max low (minimumAge r) ≤ n := max_le l a
  rw [siteRate,firstCharge,if_neg (not_lt.mpr (a.trans h)),div_le_div_iff₀ (by positivity) (by positivity)]
  suffices ceiling (2^n)*2048 ≤ 2^(11-max low (minimumAge r))*2^n by exact_mod_cast this
  apply byAge (u.trans a)
  · intro e
    rw [show 11-max low (minimumAge r)=3 by omega]
    decide
  · intro e
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 11-max low (minimumAge r) by omega)
  · intro e
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 11-max low (minimumAge r) by omega)
  · exact Nat.one_le_pow _ _ (by decide)
theorem firstPrice {a w : Path} {s i r j k J : ℕ} {x : ℤ} {rev m : Bool}
    (hs : s ≤ i) (rel : Released a w s r) (ok : Available r k m)
    (hit : FrameOf.marker ⟨Sibling w i,rev⟩ (unitTape a) (i+1) j x ()) (hj : j ≤ J) :
    siteRate (i+1+j-s) / prepaid r m ≤
      (firstCharge r (i+1-s) (i+1-s+J):ℚ)/2048 / prepaid r m := by
  rw [show i+1+j-s=i+1-s+j by omega]
  exact div_le_div_of_nonneg_right (firstBound (minAgeBound hs rel ok hit) (by omega) (by omega))
    (prepaidPos ok).le
#print axioms firstPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial

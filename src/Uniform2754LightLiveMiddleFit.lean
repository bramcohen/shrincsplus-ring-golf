import Uniform2754LightLiveLastFit
import Uniform2754LightLiveTile

/-! UNTESTED. Init-only. The computed tag row for the four middle stages (`liveTile`). The gate of `liveTile` has the same
shape as the last stage: `scale = 0` or `numerator <= row j * scale`, with `scale = liveScale q scale k x y z p h` and
index `j = 64 * (3 * h.toNat + min k 2) + (16 * a + 4 * c + d)`. The numerator is
`999 * livePass D R q k x y a c prev (T k x y z c d) (K k h)`. Taking it as `value` in `LightLiveFit.fitRow` (a maximum of
rounded-up quotients over all `k, x, y, z`, with the index decoded directly) gives a row that passes `liveTile` for
every `k + x <= q`, for any count tables `T k x` and lane tables `K k` that depend on `k` and `x`. No `sorry`. -/
namespace Uniform2754.LightLiveFit
open Uniform2754.LightPriceDigits (liveScale rangeSize rangeSize_le liveTile liveGate livePass)
open Uniform2754.LightCountBill (Counts)
open Uniform2754.LightWeightedLanes (Lanes)

/-- The numerator of the middle stage gate, as a function of all window coordinates. -/
def middleValue (D R q : Nat) (prev : Nat → Nat → Nat) (TT : Nat → Nat → Counts)
    (KK : Nat → Bool → Lanes) (h : Bool) (k x y z a c d : Nat) : Nat :=
  999 * livePass D R q k x y a c prev (TT k x y z c d) (KK k h)

/-- The computed tag row of a middle stage. -/
def middleRow (D R q scale : Nat) (p prev : Nat → Nat → Nat) (TT : Nat → Nat → Counts)
    (KK : Nat → Bool → Lanes) : Nat → Nat :=
  fitRow q scale p (middleValue D R q prev TT KK)

theorem liveTile_fit (D R q scale k x : Nat) (p prev : Nat → Nat → Nat) (TT : Nat → Nat → Counts)
    (KK : Nat → Bool → Lanes) (hkx : k + x ≤ q) :
    liveTile D R q scale k x p prev (TT k x) (KK k) (middleRow D R q scale p prev TT KK) = true := by
  unfold liveTile
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true]
  intro y hy z hz a ha c hc d hd
  have ha' : a < rangeSize x := by simpa [rangeSize] using ha
  have hc' : c < rangeSize y := by simpa [rangeSize] using hc
  have hd' : d < rangeSize z := by simpa [rangeSize] using hd
  have hj : 4+16*a+4*c+d-4 = 16*a+4*c+d := by omega
  have side : ∀ h : Bool, liveScale q scale k x y z p h = 0 ∨
      999 * livePass D R q k x y a c prev (TT k x y z c d) (KK k h) ≤
        middleRow D R q scale p prev TT KK (64*(3*h.toNat + min k 2) + (16*a+4*c+d)) *
          liveScale q scale k x y z p h := by
    intro h
    by_cases hs : liveScale q scale k x y z p h = 0
    · exact Or.inl hs
    · exact Or.inr (Nat.le_trans (le_need_mul _ _ hs) (Nat.mul_le_mul_right _
        (need_le_fitRow q scale p (middleValue D R q prev TT KK) h k x y z a c d
          (by omega) (by omega) hy hz ha' hc' hd')))
  simp only [liveGate, hj, decide_eq_true_eq]
  exact ⟨side false, side true⟩

#print axioms liveTile_fit
end Uniform2754.LightLiveFit

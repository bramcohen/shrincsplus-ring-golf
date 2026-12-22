import Uniform2754LightLiveMiddleFit
import Uniform2754LightAdvanceFixed

/-! UNTESTED. Init-only. The first two Boolean tests of `liveFullFixed` (stage 7 by `liveLastTile`, then the four middle
stages by `liveTile`) hold when the tag rows are the computed rows: `tag 0 = fitRow` of the last-stage value, and
`tag (m+1) = middleRow` of stage `7-(m+1)` with the fixed denominator, radix and advance unit. The stage data are the plain
functions of `liveFullFixed`: `base`, `stock`, and count tables `T b k x` and lane tables `K b k` indexed by stage `b`, `k`
and `x`. The conclusion lists exactly the two Boolean pieces of `liveFull` for any `k + x <= q`. No `sorry`. -/
namespace Uniform2754.LightLiveFit
open Uniform2754.LightPriceDigits (Lanes liveLastTile liveTile denFixed radixFixed advanceFixed)
open Uniform2754.LightCountBill (Counts)

theorem liveHead_fit (u q k x : Nat) (hkx : k + x ≤ q)
    (lastBase : Nat → Nat → Nat)
    (lastValue : Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (base stock : Nat → Nat → Nat → Nat) (T : Nat → Nat → Nat → Counts)
    (K : Nat → Nat → Bool → Lanes) (tag : Nat → Nat → Nat)
    (h0 : tag 0 = fitRow q (4000 * 2^144) lastBase lastValue)
    (hm : ∀ m < 4, tag (m+1) = middleRow (denFixed u (7-(m+1))) (16*radixFixed (7-(m+1))) q
      (1000 * advanceFixed u (7-(m+1)) q 1) (base (m+1)) (stock (7-(m+1)))
      (fun k x => T (7-(m+1)) k x) (fun k h => K (7-(m+1)) k h)) :
    liveLastTile q (4000 * 2^144) k x lastBase lastValue (tag 0) = true ∧
    ((List.range 4).all fun m =>
      liveTile (denFixed u (7-(m+1))) (16*radixFixed (7-(m+1))) q (1000 * advanceFixed u (7-(m+1)) q 1) k x
        (base (m+1)) (stock (7-(m+1))) (T (7-(m+1)) k x) (K (7-(m+1)) k) (tag (m+1))) = true := by
  refine ⟨?_, ?_⟩
  · rw [h0]
    exact liveLastTile_fit q (4000 * 2^144) lastBase lastValue k x hkx
  · simp only [List.all_eq_true, List.mem_range]
    intro m hmlt
    rw [hm m hmlt]
    exact liveTile_fit (denFixed u (7-(m+1))) (16*radixFixed (7-(m+1))) q
      (1000 * advanceFixed u (7-(m+1)) q 1) k x (base (m+1)) (stock (7-(m+1)))
      (fun k x => T (7-(m+1)) k x) (fun k h => K (7-(m+1)) k h) hkx

#print axioms liveHead_fit
end Uniform2754.LightLiveFit

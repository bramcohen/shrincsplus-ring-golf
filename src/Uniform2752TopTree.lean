import Uniform2754Shortage
import Uniform2752BridgeStrict
import Uniform2752BridgeWide

/-! The few-time search feeding HT0 and the HT1 short path.

* Offers are indexed by the receiving layer (docs/CountScreen2752.md).
  With either the strict or the wide screen, HT0 receives 722181 offers
  from the few-time search. Each lazy-owner bill plus the 1/2^80 collision
  allowance fits `Bridge.loss 0`. HT3 receives 1328199 offers from HT2.
  The top search charged once per key is a separate event.
* HT1 short path.  The cap vector of HT1 ends `140, 81, 69, 9, 9` at the candidate and
  `112, 75, 68, 9, 9` at 2,753 (data below).  A join of two lists of the short width `cs = 9`
  with modulus `2^0` has `cs * cs = 81` pairs, all matching, so the shortage is zero as soon as
  the cap is at most `81` (non-strict, `Uniform2754.Shortage.zero`); the candidate sits exactly on
  the bound, 2,753 has slack (`75 < 81`).  Each short child needs `r^2 ≥ cs`: `3 * 3 = 9`.
  With a depth-6 modulus one larger (`cap 82`) the condition fails.  These are cardinality
  statements, separate from the probabilistic join certificates (`Uniform2752CapsHT1`). -/
namespace Uniform2752.TopTree
open Uniform2754.Shortage
set_option autoImplicit false

theorem offers_strict : Bridge.strict.O 0 = 722181 := rfl
theorem offers_wide : Bridge.wide.O 0 = 722181 := rfl

theorem loss_zero : Bridge.loss 0 = 39 / 2^36 + 1 / 2^80 := rfl

/-- Each lazy-owner bill plus the collision allowance fits the HT0 input budget. -/
theorem bill_le_loss (u : ℕ) (hu : u = 16 ∨ u = 32 ∨ u = 64) :
    bill u + 1 / 2^80 ≤ ((Bridge.loss 0 : ℚ) : ℝ) := by
  rw [loss_zero]
  push_cast
  refine add_le_add ?_ le_rfl
  rcases hu with rfl | rfl | rfl
  · exact bill16
  · exact bill32.trans (by norm_num)
  · exact bill64.trans (by norm_num)

/-- The tail of the HT1 cap vector, depth 4 to 7 and the short width, at the candidate. -/
def ht1Candidate : List ℕ := [140, 81, 69, 9, 9]

/-- The same at 2,753. -/
def ht1Control : List ℕ := [112, 75, 68, 9, 9]

/-- The short path: no shortage at the cap `81` of the short join of width `9`. -/
theorem short_cap : short 0 9 81 = 0 := zero 9 81 (by norm_num)

/-- The short children: `3 * 3 = 9`, equality again. -/
theorem short_child : short 0 3 9 = 0 := zero 3 9 (by norm_num)

/-- 2,753 had slack. -/
theorem short_cap_control : short 0 9 75 = 0 := zero 9 75 (by norm_num)

/-- One more at depth 6 and the short path fails: the candidate is exactly on the bound. -/
theorem short_cap_bound : ¬ (82 ≤ 9 * 9) := by norm_num

#print axioms bill_le_loss
#print axioms short_cap
#print axioms short_child
end Uniform2752.TopTree

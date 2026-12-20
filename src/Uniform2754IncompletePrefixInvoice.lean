import Uniform2754IncompletePrefixEnvelope
import Uniform2754IncompletePrefixRoll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem.Tilt
variable {h : ℕ} {g : ℤ}

def invoice (v : Tilt q t h g) (R : Roots) (r : ℕ) (x a : ℚ) (p : Fin q → Spot → ℚ)
    (ys : List (Fin q)) :=
  (v.scale : ℚ) * (Extra.base a (v.marked R r x) (slotsHere g h) *
    Extra.bumps a (v.marked R r x) p (slotsHere g h) ys) / x^r

theorem billLe (v : Tilt q t h g) (R : Roots) (r : ℕ) {x a : ℚ}
    (hx : 0 ≤ x) (pos : 0 < x^r) (ha : 0 ≤ a)
    (ys : List (Fin q)) {p : Fin q → Spot → ℚ} (nn : ∀ i z, 0 ≤ p i z)
    (cap : ∀ z ∈ slotsHere g h, ∑ i ∈ unused univ ys, p i z ≤ a) :
    v.bill R p r ≤ v.invoice R r x a p ys := by
  rw [invoice,le_div_iff₀ pos,mul_comm]
  have le (s : Finset Spot) (hs : s ⊆ slotsHere g h) :
      columns p s ≤ 1 * Extra.roll a p ys s := by
    rw [one_mul]
    exact rollColumns nn s ys fun z hz => cap z (hs hz)
  simpa only [mul_one] using v.envelope R r hx ha zero_le_one nn ys p le

#print axioms billLe
end Stem.Tilt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

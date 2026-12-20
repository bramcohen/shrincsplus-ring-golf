import Uniform2754HighSourceOrderedEventOrdMultiIndependent
import Uniform2754HighSourceOrderedEventOrdMultiCompare
import Uniform2754HighSourceOrderedEventOrdMultiSlices

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (a : ℕ) (xs : List Helper)
  (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (n : ℕ)

/-- Joint mass under the independent ticket draw, including zero-mass
restrictions. All marker contributions in paid and n are held fixed. -/
theorem product_le (ht : a+4 ≤ 46) (hi : ∀ i ∈ xs, FitsHelper k x a i)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    let F := groupPay paid fee tail n
    iidValue k x a xs F ≤
      (xs.map (fun i => probability i.keep)).prod * refFold k a none xs F := by
  have hu := compare_helpers k x a none ht xs hi _ (group_slices paid fee tail n hf hn hm)
  rw [show correction none = 1 from rfl,one_pow,one_mul,←iid_eq] at hu
  exact hu

/-- The single front-block correction is raised to the number of free helpers. -/
theorem product_front (p : Fin 4) (ht : a+4 ≤ 46) (hi : ∀ i ∈ xs, FitsHelper k x a i)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    let F := frontGroup paid fee tail n p
    iidValue k x a xs F ≤ (2046/2045 : ℚ)^(xs.length * p.val) *
      ((xs.map (fun i => probability i.keep)).prod * refFold k a (some p) xs F) := by
  have hu := front_helpers k x a ht xs hi p _ (front_slices paid fee tail n p hf hn hm)
  rw [←iid_eq] at hu
  exact hu

#print axioms product_le
#print axioms product_front
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

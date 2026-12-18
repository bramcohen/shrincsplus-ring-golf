import Uniform2754ChainWarmProofYoung
import Uniform2754ChainBinsPolynomial
import Uniform2754ChainRimWarmShared
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward
open _root_.Uniform2754.Small.Packed (limb)

def up (x d u : ℕ) := (x*u+(d-1))/d

theorem upTight (x : ℕ) {d u : ℕ} (hd : 0 < d) (hu : 0 < u) :
    (x:ℚ)/d ≤ (up x d u:ℚ)/u ∧ (up x d u:ℚ)/u < (x:ℚ)/d + 1/u := by
  have a := Nat.div_add_mod (x*u+(d-1)) d
  have h := Nat.mod_lt (x*u+(d-1)) hd
  have hd' : (0:ℚ) < d := by positivity
  have hu' : (0:ℚ) < u := by positivity
  constructor
  · rw [div_le_div_iff₀ hd' hu',mul_comm _ (d:ℚ)]
    exact_mod_cast (show x*u ≤ d*up x d u by unfold up; omega)
  · rw [← sub_lt_iff_lt_add, ← sub_div,div_lt_div_iff₀ hu' hd']
    have g : d * up x d u < x * u + d := by unfold up;omega
    have t : (d:ℚ)*up x d u < (x:ℚ)*u+d := by exact_mod_cast g
    linarith

def rounded (R n data d u : ℕ) (f : ℕ → ℚ) :=
  ∑ j ∈ range n,(up (limb R data j) d u:ℚ) / u * f j

theorem priceRound (R n data : ℕ) {d u : ℕ} (hd : 0 < d) (hu : 0 < u)
    (f : ℕ → ℚ) (nn : ∀ j < n,0 ≤ f j) :
    readBatch R n data d f ≤ rounded R n data d u f ∧
    rounded R n data d u f ≤ readBatch R n data d f + (∑ j ∈ range n,f j) / u := by
  simp only [rounded,readBatch,Finset.sum_div,←sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro j hj
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (upTight _ hd hu).1 (nn j (mem_range.mp hj))
  apply sum_le_sum
  intro j hj
  have g := mul_le_mul_of_nonneg_right (upTight (limb R data j) hd hu).2.le (nn j (mem_range.mp hj))
  simpa only [add_mul,div_mul_eq_mul_div,one_mul] using g

#print axioms priceRound

theorem ageRounded {R u q : ℕ} {I : Finset Marked} {w : Marked → ℕ}
    (p k d unit : ℕ) (y : Marked) (hd : 0 < d) (hi : 0 < unit)
    (fit : ageTotal 1 (denom u (index p)) (numer u (index p)) q I w < R)
    (hu : Width u) (hq : q ≤ 28) (hs : ∀ s ∈ I,Sound s q)
    (eq : ∀ s ∈ I,young s = y) (f : Slot → ℚ) (pos : ∀ x,0 ≤ f (.inl x)) :
    arrive u k q p (rowMass I w d) f ≤
    let r := q-y.base.size
    let a := denom u (index p)
    let data := ageTotal R a (numer u (index p)) q I w
    dualScan y.base.two y.two fun i h =>
      rounded R (r+1) data (d*a^r) unit fun m =>
        if i+m<k then f (.inl (compress y (i+m) i h)) else 0 := by
  rw [arriveGrouped p k d y fit hu hq hs eq]
  have ha := (measured hu (index p)).1
  simp only [sendAge,dualScan,scan]
  iterate 2
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (by unfold Cohorts.unit; positivity)
  refine (priceRound _ _ _ (by positivity) hi _ ?_).1
  intro j _
  split
  · exact pos _
  exact le_rfl

#print axioms ageRounded

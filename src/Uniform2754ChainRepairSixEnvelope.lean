import Uniform2754ChainRepairSixUpper
import Uniform2754ChainRepairSixSupply
import Uniform2754ChainRepairGross
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

namespace Fees
abbrev Slice := (Σ _ : ℕ,ℕ) → ℚ

def upperPrice (s A h : ℕ) (D : ℕ → ℚ) (W : Slice) :=
  ∑ x∈indices,topTail s A h D x.1 x.2 * W x

structure Group (A : ℕ) (D : ℕ → ℚ) (W : Slice) (E : ℕ → ℕ → ℚ) (p : Rates) (a : ℕ) : Prop where
  count : a≤A
  cost : ∀ i≤A,∀ j,E i j ≤ D j
  positive : ∀ x∈indices,0≤W x
  dominating : ∀ M,∀ x∈indices,tensor p a M x ≤ W x

theorem chargeBound {A a k N : ℕ} {D : ℕ → ℚ} {W : Slice}
    {E : ℕ → ℕ → ℚ} {p : Rates} (e : Group A D W E p a)
    (nn : ∀ i j,0≤E i j) (w : k≤a) (M : Finset (Fin 4)) :
    price p s E N a k M ≤ upperPrice s A (N-a) D W := by
  apply sum_le_sum
  intro x h
  have b := tailBound (s:=s) (N:=N) e.count w nn e.cost x.1 x.2
  exact le_trans (mul_le_mul_of_nonneg_left (e.dominating M x h) b.1)
    (mul_le_mul_of_nonneg_right b.2 (e.positive x h))

theorem rankBound (j : Fin 11) {A k d N c : ℕ} {D : ℕ → ℚ} {W : Slice}
    {E : ℕ → ℕ → ℚ} {p : Rates} (e : Group A D W E p (k+d))
    (nn : ∀ i j,0≤E i j) (w : c≤k+d) :
    Visits.chart j c (price p s E) N k d ≤ 6^d * upperPrice s A (N-(k+d)) D W :=
  Visits.gross j c N k d _ _ w fun _ u M => chargeBound e nn u M
#print axioms rankBound
end Fees

end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


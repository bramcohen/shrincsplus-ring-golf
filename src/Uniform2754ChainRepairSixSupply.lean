import Uniform2754ChainRepairSixPool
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
def price (p : Rates) (s : ℕ) (E : ℕ → ℕ → ℚ) : Ask := fun N a k M =>
  ∑ x∈indices, settleTail s N a k E x.1 x.2 * tensor p a M x

theorem certified {q z : ℕ} {p : Rates} {E : ℕ → ℕ → ℚ} {P : Ask}
    (e : Valid n s q z p) (f : ∀ i j,0≤E i j)
    (g : ∀ N≤n,∀ a≤N,∀ k≤a,∀ M,price p s E N a k M ≤ P N a k M) :
    numerical q z n s E P := by
  intro N w a h k l M
  refine le_trans ?_ (g N w a h k l M)
  unfold price askCost
  rw [castDown,←tensorEq]
  have hd : (holesFor M).length≤4 := List.length_filter_le ..
  refine (transferBound s q z p _ e ?_ (holesFor M) a 0 0 (by omega)).2
  intro j t
  apply mul_nonneg (Nat.cast_nonneg _)
  apply sum_nonneg
  exact fun r _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (rentalNN _) _) (f _ _))
#print axioms certified
end Fees

end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


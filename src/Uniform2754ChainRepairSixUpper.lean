import Uniform2754ChainRepairReceipt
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
def topTail (s n h : ℕ) (D : ℕ → ℚ) : TicketTail :=
  fun j l => (h.descFactorial j:ℚ) * reserves s n 0 l (h-j) (fun _ => D)

theorem tailBound {N a k : ℕ} {D : ℕ → ℚ} {E : ℕ → ℕ → ℚ}
    (w : a≤n) (u : k≤a) (p : ∀ i j,0≤E i j) (e : ∀ i≤n,∀ j,E i j ≤ D j) (j l : ℕ) :
    0≤ settleTail s N a k E j l ∧
    settleTail s N a k E j l ≤ topTail s n (N-a) D j l := by
  have nn := rentalNN s
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg nn _) (p _ _)))
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have nd (j : ℕ) : 0≤D j := le_trans (p 0 j) (e 0 (Nat.zero_le _) j)
  unfold reserves
  refine le_trans (b:=∑ t∈range (a-k+1), ((n-0).choose t:ℚ) *
    (rental s ^ t * D (l+t+(N-a-j)))) ?_ ?_
  · refine sum_le_sum fun i _ => mul_le_mul ?_ ?_ ?_ (Nat.cast_nonneg _)
    · exact Nat.cast_le.mpr (Nat.choose_le_choose i (by omega))
    · exact mul_le_mul_of_nonneg_left (e k (by omega) _) (pow_nonneg nn _)
    exact mul_nonneg (pow_nonneg nn _) (p _ _)
  refine sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => ?_
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg nn _) (nd _))
#print axioms tailBound
end Fees

end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


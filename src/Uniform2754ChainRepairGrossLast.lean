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
namespace Visits
open _root_.Uniform2754.Transition (centeredMenu arrivalMenu byRuns byVisits many bucket
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

theorem payLast (n c H : ℕ) (X : Fare) (small : Supply) (large : ℕ → ℕ → ℚ)
    (h : c≤H)
    (lo : ∀ N≤n,∀ k d,k+d≤N → k+d<H →
        chart 8 c (asAsk X) N k d ≤ small N k d)
    (hi : ∀ N≤n,∀ a≤N,H≤a → ∀ i≤a,∀ m≤4,X i (N-a) m ≤ large N a)
    (k l : ℕ) (w : k+l≤n) :
    quote c X k l ≤ ∑ d∈range (l+1), (l.choose d:ℚ) *
      (if k+d<H then small (k+l) k d else 6^d*large (k+l) (k+d)) := by
  apply sum_le_sum
  intro d hd
  have v := mem_range.mp hd
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  split
  · exact lo _ w _ _ (by omega) (by omega)
  refine gross 8 _ _ _ _ _ _ (by omega) ?_
  intro i b M
  exact hi _ w (k+d) (by omega) (by omega) i b M.card (by simpa using card_le_univ M)
#print axioms payLast

end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


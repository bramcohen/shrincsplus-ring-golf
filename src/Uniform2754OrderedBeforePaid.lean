import Uniform2754HighEndpointFine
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

namespace Forest.Physical
open Direct

/-- Direct pricing of the early dates permits one union charge for the long
lengths, before summing their individual occurrence probabilities. -/
def BeforePaid (G : Fin 3 → ℕ → ℕ) : Prop :=
  ∀ k i, i < 98 → Active k (i+1) →
    HighSource.weighted HighSource.before k (i+1) ≤
      fullPrice k (i+1) + (G k (i+1):ℚ)/2^20

theorem BeforePaid.of_shared {G : Fin 3 → ℕ → ℕ}
    (gap : ∀ k n,29 ≤ n → n ≤ 73 → Active k n → sharedInvoice k n (G k n)) :
    BeforePaid G := by
  intro k i hi a
  have m := activeRange k ⟨i,hi⟩ a
  exact (activeLine k i hi a).trans ((gap k _ a.1 m a).paid a.1 m)

theorem poolFinePaid (G : Fin 3 → ℕ → ℕ) (p pF : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (last lastF : Fin 3 → ℕ → ℕ → ℚ)
    (gap : BeforePaid G)
    (start : ∀ k n,29 ≤ n → n ≤ 73 → Active k n →
      ∀ j,j<26 → ∀ m,piece k n j m ≤ p k n j m)
    (lateFine : ∀ k e, AtBy fineDest k e →
      ∀ j,26≤j → j<32 → ∀ m,piece k (e+1) j m ≤ pF k (e+1) j m)
    (shortFine : ∀ k e, AtBy fineDest k e →
      ∀ j,26≤j → j<32 → occurrenceCost (partialAt j 11) k (e+1) ≤ lastF k (e+1) j)
    (late : ∀ k e,AtEndpoint k e →
      ∀ j,32≤j → j<44 → ∀ m,piece k (e+1) j m ≤ p k (e+1) j m)
    (short : ∀ k e,AtEndpoint k e →
      ∀ j,32≤j → j<34 → occurrenceCost (partialAt j 11) k (e+1) ≤ last k (e+1) j) :
    largeBill (during deepRate) ≤ programFine G p pF last lastF / 10^6 := by
  unfold programFine programBy
  rw [le_div_iff₀ (by norm_num : (0:ℚ)<10^6), mul_comm, HighSource.billIdentity]
  refine sum_le_sum fun k _ => ?_
  rw [sum_add_distrib, groupedSplitBy fineLifts destLifts]
  simp only [sum_add_distrib]
  rw [add_assoc]
  refine add_le_add (sum_le_sum fun i hi => ?_) (add_le_add (sum_le_sum fun i _ => ?_)
    (sum_le_sum fun i _ => ?_))
  · by_cases a : Active k (i+1)
    · rw [if_pos a]
      have m := activeRange k ⟨i,mem_range.mp hi⟩ a
      refine (gap k i (mem_range.mp hi) a).trans ?_
      exact add_le_add_left (startLe (start k _ a.1 m a)) _
    rw [if_neg a,HighSource.weighted,if_neg a]
  · exact endBy fineLifts (le_refl 26) i
      (fun hat j l h _ m => lateFine k i hat j l h m) (fun hat j l h _ => shortFine k i hat j l h)
  · exact endBy destLifts (by norm_num) i
      (fun hat j l h _ m => late k i hat j l h m) (fun hat j l _ s => short k i hat j l s)

#print axioms poolFinePaid
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

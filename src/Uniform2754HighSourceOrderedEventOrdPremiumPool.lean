import Uniform2754HighSourceOrderedEventOrdPremiumReference
import Uniform2754HighSourceOrderedEventOrdPremiumScale

/-! The joint charges may share visits across Direct and cover days.
Only their aggregate within this block must fit. The empty contribution
can be bounded separately by a new all-Direct price. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} (k : Fin 3) (x : Ticket) (b : ℕ) (R : Finset (Fin 4))
    (H : Fin q → Ticket → Prop) (out : Ticket → RE)
    (F : (Fin q → St) → ℚ)

def endValue (v : Bucket q) := F (fun i => (out (v i)).e)

theorem valid_pool (u j : ℕ)
    (ho : ∀ y d, (out y).r d = true ↔ resolves k x y (4*b + d.val))
    (p : ↥R → ℚ) (cost : Finset ↥R → ℚ)
    (hd : directSlice k x (4*b) R H (endValue out F) ∅ ≤ cost ∅)
    (hj : ∀ S : Finset ↥R, S.Nonempty →
      jointSlice k x (4*b) R H (endValue out F) S ≤ cost S)
    (hbudget : ∑ S, cost S ≤ blockScale u j b R *
      ∑ S, directSlice k x (4*b) R H (endValue out F) S * ∏ d ∈ S, p d) :
    avg (fun v => Masks.ind (history H v ∧ BlockValid k x (4*b) R v) * endValue out F v) ≤
      blockScale u j b R * reference R H out p F := by
  rw [valid_split,reference_split k x (4*b) R H out ho]
  apply le_trans _ hbudget
  apply sum_le_sum
  intro S _
  rcases S.eq_empty_or_nonempty with e|hne
  · rw [e,empty_slice]
    exact hd
  · exact hj S hne

#print axioms valid_pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

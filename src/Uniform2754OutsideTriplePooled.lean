import Uniform2754OutsideTripleSkew
import Uniform2754OutsideTripleRepairHalf
import Uniform2754OutsideTripleRepairDrop
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

/-- Branches may use different target tickets. Balance is needed only
on the total majorants within the selected group of histories. -/
theorem pooled {ι : Type} (s : Finset ι) {k : Fin 3} {t n : ℕ}
    (u v : ι → Ticket) (A B : ι → Bucket n → ℚ)
    (nn : ∀ i a, 0 ≤ A i a) (nn' : ∀ i a, 0 ≤ B i a)
    (lo hi d : ι → ℕ)
    (side : ∀ i, (lo i=0 ∧ hi i=12) ∨ (lo i=12 ∧ hi i=24))
    (hd : ∀ i, d i < 12) (ht : t < 44) (hn : n ≤ 28)
    (P : ∀ i, Band k t (u i) (A i) (lo i) (hi i))
    (Q : ∀ i, Drop k t (v i) (B i) (d i))
    (balance : 3*(∑ i ∈ s,(P i).C []) ≤ 5*(∑ i ∈ s,(Q i).C [])) :
    (∑ i ∈ s,(mass (A i) (fun a => repair t k n a (u i)) +
      mass (B i) (fun a => repair t k n a (v i)))) ≤
      1/64 * ∑ i ∈ s,((P i).C []+(Q i).C []) := by
  refine Parity.pooledSkew s _ _ _ _ (fun i _ => half (nn i) (P i) (side i) ht hn)
    (fun i _ => far (nn' i) (Q i) (hd i) ht hn) ?_ balance
  exact sum_nonneg fun i _ => le_trans
    (sum_nonneg (fun a _ => ite_nonneg (nn' i a) le_rfl)) ((Q i).base .start)

#print axioms pooled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair

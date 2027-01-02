import Uniform2754OutsideTripleFiveLocal
import Uniform2754OutsideTripleExceptionSeveral
import Uniform2754OutsideTripleLoadBandSynthetic
import Uniform2754OutsideTripleExceptionSynthetic
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Function Tensor Parity
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
section
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

theorem allCounts (F : Finset (Fin n)) (nn : ∀ a,0 ≤ W a)
    (rates : remainingRates k t r W F) (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r ∧ allOffered k t r F a) ≤
      (1/1000+waive F.card) * mass W (allOffered k t r F) := by
  have pos : 0 ≤ mass W (allOffered k t r F) :=
    sum_nonneg fun a _ => ite_nonneg (nn a) le_rfl
  by_cases many : 5 ≤ F.card
  · refine le_trans ?_ (le_mul_of_one_le_left pos (by rw [waive,if_pos many]; norm_num))
    unfold mass
    apply sum_le_sum
    intro a _
    split
    · rename_i h
      rw [if_pos h.2]
    exact ite_nonneg (nn a) le_rfl
  rw [waive,if_neg many]
  by_cases no : F.card=0
  · have empty := card_eq_zero.mp no
    subst F
    have a := zeroUsed nn rates ht hn
    have b : 0 ≤ ∑ x,W x := sum_nonneg (fun x _ => nn x)
    simp only [allOffered,notMem_empty,false_implies,implies_true,and_true,card_empty,
      Nat.cast_zero,zero_div,add_zero]
    refine a.trans ?_
    have e : mass W (allOffered k t r ∅) = ∑ x,W x := by simp [mass,allOffered]
    rw [e]
    exact mul_le_mul_of_nonneg_right (by norm_num) b
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
    (by norm_num : (0:ℚ) ≤ 1/1000)) pos)
  by_cases one : F.card=1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp one
    have p : ExceptRates k t r W i 30 := by
      simpa only [remainingRates,mem_singleton,ExceptRates,ne_eq] using rates
    have eq : allOffered k t r {i} = (fun a => Used (Event.tapes k a) (Event.path k r) (t+1) i) := by
      funext a; simp [allOffered]
    simpa only [eq,card_singleton,Nat.cast_one] using
      (denseOffer nn p ht hn)
  refine manyOffers F nn ?_ (by omega) (by omega) ht hn
  intro e he _
  obtain ⟨p,pos,b,loc⟩ := rates e he
  exact ⟨p,pos,(sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => pos i)).trans b,loc⟩

theorem allTagged (k : Fin 3) (r : Ticket) (F : Finset (Fin n)) (ht : t ≤ 19) (hn : n ≤ 28)
    (G : (↥F → Ticket) → (Fin n → Terminal) → ℚ) (nn : ∀ a z,0 ≤ G a z) :
    mass (fun a => G (fun l => a l.val) (tag k ∘ a))
      (fun a => repair t k n a r ∧ allOffered k t r F a) ≤
      (13:ℚ)^heavy F.card * (1/1000 + grant F.card) *
      mass (fun a => G (fun l => a l.val) (tag k ∘ a)) (allOffered k t r F) := by
  refine (allCounts F (fun _ => nn _ _) (taggedFamily k r F ht hn G nn) (by omega) hn).trans ?_
  exact mul_le_mul_of_nonneg_right (Parity.slot _ (by norm_num))
    (sum_nonneg fun _ _ => ite_nonneg (nn _ _) le_rfl)

#print axioms allTagged
end

variable {n : ℕ} {k : Fin 3} {j : ℕ} {r : Ticket} {W : Bucket n → ℚ}

theorem syntheticPins (v : Names n) (F : Finset (Fin n))
    (gen : Triple.near v.1 = 1)
    (turn : (Event.path k r).dir (j+1) = (firstFrame k r j).turnBit false)
    (nn : ∀ a,0 ≤ W a)
    (rates : remainingRates k (j+1) r W (insert (v.2 2) F))
    (hj : j ≤ 27) (hn : n ≤ 28) :
    mass W (fun a => pins j k a r v ∧ repair (j+1) k n a r ∧ allUsed k (j+1) r F a) ≤
      (13:ℚ)^heavy F.card * (1/128+grant F.card) *
        mass W (synthEvent k (j+1) r F (v.2 2)) := by
  have m := syntheticOffers F (v.2 2) nn rates (by omega) hn
  refine le_trans ?_ (m.trans (mul_le_mul_of_nonneg_right
    (Parity.slot _ (by norm_num)) (sum_nonneg fun _ _ => ite_nonneg (nn _) le_rfl)))
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    have e : synthEvent k (j+1) r F (v.2 2) a := ⟨syntheticFar h.1 gen turn,h.2.2⟩
    rw [if_pos (And.intro h.2.1 e)]
  split
  · exact nn _
  exact le_rfl

#print axioms syntheticPins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair

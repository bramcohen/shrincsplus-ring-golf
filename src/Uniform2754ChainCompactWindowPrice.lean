import Uniform2754SmallPinPooled
import Uniform2754ChainCompactWindowShift
import Uniform2754OutsideTripleRepairPivot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Length
open Finset Contacts Batch Function Interior.Traffic
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option Elab.async false
set_option maxRecDepth 22000
variable {k : Fin 3} {t n d c s m : ℕ} {r : Ticket} {i : Fin n} {S : Finset (Fin n)}
    {W : Bucket n → ℚ} {ρ : Fin n → ℕ → ℚ}

def passes (k : Fin 3) (t : ℕ) (r : Ticket) (S : Finset (Fin n)) (d m : ℕ)
    (a : Bucket n) := m ≤ pool k t r a S d

def bill (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ)
    (S : Finset (Fin n)) (d m : ℕ) :=
  ∑ a, if passes k t r S d m a then W a else 0

def offer (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ)
    (S : Finset (Fin n)) (d m : ℕ) (i : Fin n) (c : ℕ) :=
  ∑ a, if usable k t r (a i) c ∧ passes k t r (S.erase i) d (m-2^(10-c)) a then W a else 0

def Rates (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ)
    (ρ : Fin n → ℕ → ℚ) :=
  ∀ i c, c < 9 → ∀ a, (∑ x, if Interior.Traffic.LeftAt k t r c x then W (update a i x) else 0)
    ≤ ρ i c * ∑ x,W (update a i x)

theorem localOffer (rates : Rates k t r W ρ) (hc : c < 9) :
    offer k t r W S d m i c ≤ ρ i c * bill k t r W (S.erase i) d (m-2^(10-c)) := by
  unfold offer bill
  apply pivot_bound _ _ i
  intro a
  have unchanged (x : Ticket) :
      passes k t r (S.erase i) d (m-2^(10-c)) (update a i x) ↔
      passes k t r (S.erase i) d (m-2^(10-c)) a := by
    unfold passes pool
    apply iff_of_eq
    apply congrArg (fun z => m-2^(10-c) ≤ z)
    apply sum_congr rfl
    intro j hj
    rw [update_of_ne (mem_erase.mp hj).1]
  have yes (x : Ticket) : usable k t r x c ↔ Interior.Traffic.LeftAt k t r c x :=
    and_iff_right (show c < 10 by omega)
  by_cases ok : passes k t r (S.erase i) d (m-2^(10-c)) a
  · simpa only [unchanged,ok,and_true,if_true,update_self,yes] using rates i c hc a
  simp only [unchanged,ok,and_false,if_false,sum_const_zero,mul_zero,le_refl]

theorem shiftedBill (nn : ∀ a,0 ≤ W a) (lo : 2 ≤ s) :
    ((m-S.card*s:ℕ):ℚ) * bill k t r W S d m ≤
      ∑ i ∈ S, ∑ c ∈ Ico d 9, ((min m (2^(10-c))-s:ℕ):ℚ) * offer k t r W S d m i c := by
  unfold bill offer
  simp only [mul_sum]
  rw [show (∑ i ∈ S, ∑ c ∈ Ico d 9, ∑ a, ((min m (2^(10-c))-s:ℕ):ℚ) *
    (if usable k t r (a i) c ∧ passes k t r (S.erase i) d (m-2^(10-c)) a then W a else 0)) =
    ∑ a, ∑ i ∈ S, ∑ c ∈ Ico d 9, ((min m (2^(10-c))-s:ℕ):ℚ) *
    (if usable k t r (a i) c ∧ passes k t r (S.erase i) d (m-2^(10-c)) a then W a else 0) by
      rw [sum_comm (s:=univ)]
      exact sum_congr rfl fun i hi => sum_comm]
  apply sum_le_sum
  intro a _
  by_cases h : passes k t r S d m a
  · rw [if_pos h]
    have le := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (sieve (show m ≤ pool k t r a S d from h) lo)) (nn a)
    refine le.trans ?_
    simp only [Nat.cast_sum,sum_mul]
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro c hc
    by_cases e : usable k t r (a i) c ∧ m-2^(10-c) ≤ pool k t r a (S.erase i) d
    · unfold fire passes
      rw [if_pos e,if_pos e]
    · unfold fire passes
      rw [if_neg e,if_neg e,Nat.cast_zero,zero_mul,mul_zero]
  rw [if_neg h,mul_zero]
  exact sum_nonneg fun i hi => sum_nonneg fun c hc =>
    mul_nonneg (Nat.cast_nonneg _) (ite_nonneg (nn a) le_rfl)

theorem splitBill (nn : ∀ a,0 ≤ W a) :
    bill k t r W S d m ≤ bill k t r W S (d+1) m + ∑ i ∈ S,offer k t r W S d m i d := by
  unfold bill offer
  rw [sum_comm (s:=S),←sum_add_distrib]
  apply sum_le_sum
  intro a _
  have nn' (i : Fin n) (_ : i ∈ S) : 0 ≤
      if usable k t r (a i) d ∧ passes k t r (S.erase i) d (m-2^(10-d)) a then W a else 0 :=
    ite_nonneg (nn a) le_rfl
  split
  · rename_i h
    rcases splitDepth h with pass|⟨i,hi,yes,pay⟩
    · rw [if_pos (show passes k t r S (d+1) m a from pass)]
      exact le_add_of_nonneg_right (sum_nonneg nn')
    have le := single_le_sum nn' hi
    rw [if_pos ⟨yes,pay⟩] at le
    exact le_add_of_nonneg_of_le (ite_nonneg (nn a) le_rfl) le
  · exact add_nonneg (ite_nonneg (nn a) le_rfl) (sum_nonneg nn')

theorem boundOffer (rates : Rates k t r W ρ)
    (nonneg : ∀ i c, 0 ≤ ρ i c) (hc : c < 9)
    {p b : ℚ} (paid : ∀ i ∈ S, bill k t r W (S.erase i) d (m-2^(10-c)) ≤ b)
    (total : ∑ i ∈ S,ρ i c ≤ p) (hb : 0 ≤ b) :
    ∑ i ∈ S, offer k t r W S d m i c ≤ p*b := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right total hb)
  rw [sum_mul]
  exact sum_le_sum fun i hi => (localOffer rates hc).trans
    (mul_le_mul_of_nonneg_left (paid i hi) (nonneg i c))

#print axioms splitBill
#print axioms boundOffer
#print axioms localOffer
#print axioms shiftedBill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Length

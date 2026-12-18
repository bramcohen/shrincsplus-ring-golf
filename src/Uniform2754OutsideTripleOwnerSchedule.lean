import Uniform2754OutsideTripleOwnerMixed
import Uniform2754OutsideTripleOverlapPeelEarlier
import Uniform2754OutsideTripleOverlapPeelLater
import Uniform2754OutsideTripleOwnerFresh
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
variable {n t b : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ}

structure Schedule (n : ℕ) where
  times : Fin n → Finset ℕ
  limit : ∀ i, ∀ j ∈ times i, j < 44
  single : ∀ j, (univ.filter fun i => j ∈ times i).card ≤ 1

namespace Schedule
variable (S : Schedule n)

def prior (t g : ℕ) := univ.filter fun i => g ≤ t ∧ t-g ∈ S.times i

theorem scarce (t g : ℕ) : (S.prior t g).card ≤ 1 := by
  refine le_trans (card_le_card ?_) (S.single (t-g))
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.2⟩

def span (t : ℕ) (i : Fin n) : ℕ :=
  if i ∈ S.prior t 9 then 9 else if i ∈ S.prior t 10 then 10 else 11

theorem interval (t : ℕ) (i : Fin n) : 9 ≤ S.span t i ∧ S.span t i ≤ 11 := by
  unfold span
  split_ifs <;> omega

theorem window {a : Bucket n} {i : Fin n} (hb : b ≤ 1)
    (away : t+1 ∉ S.times i)
    (seen : ∀ j∈S.times i,Used (Event.tapes k a) (Event.path k r) j i)
    (hit : At k t r (0,b) (a i)) (j : ℕ) (hj : j∈S.times i) :
    j+S.span t i ≤ t ∨ t+10+b ≤ j := by
  by_cases old : j ≤ t
  · have l := (Repair.earlier (u:=t-j) hb (by omega) hit (seen j hj)).1
    left
    by_cases e : t-j=9
    · have mem : i ∈ S.prior t 9 := mem_filter.mpr ⟨mem_univ _,by omega,by rwa [show t-9=j by omega]⟩
      rw [span,if_pos mem]
      omega
    by_cases e' : t-j=10
    · have mem : i ∈ S.prior t 10 := mem_filter.mpr ⟨mem_univ _,by omega,by rwa [show t-10=j by omega]⟩
      unfold span
      split_ifs <;> omega
    have := S.interval t i
    omega
  right
  have ne : t+1 ≠ j := by rintro rfl; contradiction
  by_contra fail
  exact noNearby (d:=j-(t+1)) hb (by omega) (by omega) hit
    (by rw [show t+1+(j-(t+1))=j by omega]; exact seen j hj)

def fee (t b : ℕ) (i : Fin n) : ℚ := 1/((2:ℚ)^(S.span t i+b-2)-1)

theorem feePair (nn : ∀ a,0 ≤ W a)
    (price : ∀ b ≤ 1, ∀ i, Repair.Local k t r W i (0,b) (S.fee t b i))
    (hn : n ≤ 28) :
    (∑ i,∑ l, ∑ a : Bucket n, if At k t r (0,0) (a i) ∧ At k t r (0,1) (a l)
      then W a else 0) ≤ 1/512 * ∑ a,W a := by
  refine mixedPair (S.scarce t 9) (S.scarce t 10) nn ?_ ?_ hn
  · intro i
    have eq : spanRate (S.prior t 9) (S.prior t 10) (1/127) (1/255) (1/511) i = S.fee t 0 i := by
      unfold fee span spanRate
      split_ifs <;> norm_num
    rw [eq]
    exact price 0 (by decide) i
  intro i
  have eq : spanRate (S.prior t 9) (S.prior t 10) (1/255) (1/511) (1/1023) i = S.fee t 1 i := by
    unfold fee span spanRate
    split_ifs <;> norm_num
  rw [eq]
  exact price 1 (by decide) i

#print axioms feePair
#print axioms window
end Schedule
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior

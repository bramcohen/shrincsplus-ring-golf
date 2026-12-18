import Uniform2754OrdinaryHistoryMarks
import Uniform2754OrdinaryHistoryArrivalProduct
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {H X : Type} {p : X → Path} {u b : ℕ} {key : X → Fin u}
    {w : Path} {Z : Finset X} {M : ℚ} {g : H → Status} {j : H}

def pairTag (g : H → Status) (a : ℕ) (j : H) : ℚ :=
  (if tagged g a 2 j then 2 else 1)*(if tagged g a 4 j then 4 else 1)

def bump (g : H → Status) (b : ℕ) (j : H) :=
  pairTag g (b-2) j * pairTag g (b-3) j

theorem tagLower (a : ℕ) : 1 ≤ pairTag g a j := by
  unfold pairTag
  split_ifs <;> norm_num

theorem bumpLower : 1 ≤ bump g b j :=
  one_le_mul_of_one_le_of_one_le (tagLower _) (tagLower _)

theorem tagUpper [Fintype H] (un : unique g) (a : ℕ) : ∏ j,pairTag g a j ≤ 8 := by
  unfold pairTag
  rw [prod_mul_distrib,prodSingle _ _ (un a 2 (by simp)),prodSingle _ _ (un a 4 (by simp))]
  split_ifs <;> norm_num

theorem bumpUpper [Fintype H] (un : unique g) (b : ℕ) : ∏ j,bump g b j ≤ 64 := by
  unfold bump
  rw [prod_mul_distrib]
  exact (mul_le_mul (tagUpper un _) (tagUpper un _)
    (prod_nonneg fun _ _ => zero_le_one.trans (tagLower _)) (by norm_num)).trans (by norm_num)

theorem tagCover {a i r : ℕ} {m : Bool} (e : g j=.released a i r m)
    (hr : r=1 ∨ r=2 ∨ r=4) : (premium r m : ℚ) ≤ pairTag g a j := by
  cases m
  · simpa [premium] using (tagLower (g:=g) (j:=j) a)
  rcases hr with rfl|rfl|rfl
  · simpa [premium] using (tagLower (g:=g) (j:=j) a)
  · rw [pairTag,if_pos (show tagged g a 2 j from ⟨i,e⟩)]
    split <;> norm_num [premium]
  rw [pairTag,if_pos (show tagged g a 4 j from ⟨i,e⟩)]
  split <;> norm_num [premium]

theorem slotCheap (hu : Width u) (old : History p key w Z b M (g j))
    (off : (g j).live=false) (i : ℕ) :
    (g j).rate u b i ≤ (2:ℚ)/4096 * bump g b j := by
  have one : 1 ≤ bump g b j := bumpLower
  cases e : g j with
  | centered => simp [e,Status.live] at off
  | pending => exact (startSmall hu b).trans (le_mul_of_one_le_right (by norm_num) one)
  | released a d r m =>
    rw [e] at old
    have hc := tagCover e old.2.2.2.2.1.1
    have two : b-a=2 → (premium r m:ℚ) ≤ bump g b j := by
      intro h
      rw [bump,show b-2=a by omega]
      exact hc.trans (le_mul_of_one_le_right (zero_le_one.trans (tagLower _)) (tagLower _))
    have three : b-a=3 → (premium r m:ℚ) ≤ bump g b j := by
      intro h
      rw [bump,show b-3=a by omega]
      exact hc.trans (le_mul_of_one_le_left (zero_le_one.trans (tagLower _)) (tagLower _))
    rw [Status.rate,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    unfold enter
    split_ifs <;> push_cast <;> solve | linarith | linarith [two (by assumption)] | linarith [three (by assumption)]

#print axioms slotCheap
#print axioms bumpUpper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival

import Uniform2752TopScan

/-! See docs/reduction/LogCapTopPath2752.md. -/
namespace Alias29.U2752.SignerLog.WalkPrice
open Uniform2752.Top Finset
set_option autoImplicit false
set_option maxHeartbeats 1800000

def size (j : ℕ) := (row j).child

theorem siblings {j : ℕ} (lo : 1 ≤ j) (hi : j < 412) :
    cap (2*j) = size j ∧ cap (2*j+1) = size j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  exact (schedule ⟨k,by omega⟩).2.2

private theorem cut (w : ℕ → ℕ) (a b d : ℕ) (ha : 1 ≤ a) (hb : a ≤ b)
    (eq : ∀ j, a ≤ j → j < b → size j = d) :
    ∑ j ∈ Ico 1 b, w (size j) = (∑ j ∈ Ico 1 a, w (size j)) + (b-a)*w d := by
  rw [← sum_Ico_consecutive _ ha hb]
  congr 1
  rw [sum_congr rfl (fun j hj => congrArg w (eq j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2)),
    sum_const, Nat.card_Ico, smul_eq_mul]

theorem by_size (w : ℕ → ℕ) :
    ∑ j ∈ Ico 1 412, w (size j) =
      1*w 7183 + 2*w 1492 + 4*w 543 + 8*w 263 + 16*w 180 +
      32*w 144 + 39*w 140 + 25*w 14 + 78*w 13 + 206*w 5 := by
  rw [cut w 206 412 5 (by decide) (by decide) (by
    intro j lo hi
    unfold size row
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    split <;> rfl)]
  rw [cut w 128 206 13 (by decide) (by decide) (by
    intro j lo hi
    unfold size row
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)])]
  rw [cut w 103 128 14 (by decide) (by decide) (by
    intro j lo hi
    unfold size row
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)])]
  rw [cut w 64 103 140 (by decide) (by decide) (by
    intro j lo hi
    unfold size row
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)])]
  rw [cut w 32 64 144 (by decide) (by decide) (by
    intro j lo hi
    unfold size row
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)])]
  rw [cut w 16 32 180 (by decide) (by decide) (by
    intro j lo hi
    unfold size row
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)])]
  rw [cut w 8 16 263 (by decide) (by decide) (by
    intro j lo hi
    unfold size row
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)])]
  rw [cut w 4 8 543 (by decide) (by decide) (by
    intro j lo hi
    unfold size row
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)])]
  rw [cut w 2 4 1492 (by decide) (by decide) (by
    intro j lo hi
    unfold size row
    rw [if_neg (by omega), if_pos (by omega)])]
  rw [cut w 1 2 7183 (by decide) (by decide) (by
    intro j lo hi
    unfold size row
    rw [if_pos (by omega)])]
  simp only [Ico_self, sum_empty, zero_add]

theorem blocks : ∑ j ∈ Ico 1 412, 4 * size j = 119140 := by
  rw [by_size (fun d => 4*d)]

theorem ordinary :
    (∑ j ∈ Ico 1 412, (62 * size j ^ 2 + 13500 * size j)) + 1500*824 = 4107830338 := by
  rw [by_size (fun d => 62*d^2 + 13500*d)]
  decide

#print axioms siblings
#print axioms blocks
#print axioms ordinary
end Alias29.U2752.SignerLog.WalkPrice

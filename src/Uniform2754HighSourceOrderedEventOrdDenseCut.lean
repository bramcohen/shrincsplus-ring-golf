import Uniform2754HighSourceOrderedEventOrdDenseTransfer

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
namespace Dense
open Finset
noncomputable section
local notation "C" => ZMod 2049
local notation "U" => (8628 / 100000 : ℚ)
set_option maxHeartbeats 1000000

variable (s : Bool) (K R : Finset C)
def lineP (c : C) := Pf (fun j => W s K R (c + ↑j)) 2048 0

theorem line_nonneg (c : C) : 0 ≤ lineP s K R c := by
  unfold lineP
  rw [Pf_eq_prod]
  exact prod_nonneg fun _ _ => (wt_pos _ _ _ _).le

theorem P_eq (c : C) : P s K R = lineP s K R c * W s K R (c-1) := by
  have e : c + (2048 : ℕ) = c-1 := by
    rw [sub_eq_add_neg, show ((2048 : ℕ) : C) = -1 by decide]
  unfold lineP P
  rw [Pf_eq_prod, ← e]
  simp only [zero_add]
  rw [← prod_range_succ (fun j : ℕ => W s K R (c + ↑j))]
  symm
  refine prod_bij (fun j _ => c + ↑j) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj h
    have h' := congrArg ZMod.val (add_left_cancel h)
    rwa [ZMod.val_natCast_of_lt (mem_range.mp hi), ZMod.val_natCast_of_lt (mem_range.mp hj)] at h'
  · intro j _
    exact ⟨(j-c).val, mem_range.mpr (ZMod.val_lt _), by rw [ZMod.natCast_zmod_val]; abel⟩

def bE (h : Bool) : ℚ := if h then 8 else 1
def bO (h : Bool) : ℚ := if h then 1 else 43
def cost (h : Bool) : ℚ := if h then 2.7 else 1.01

theorem ends (s h n : Bool) :
    bounded (1,0,1) (bE h) (vec s h n) ∧ bounded (U,1,1) (bO h) (vec s h n) := by
  cases s <;> cases h <;> cases n <;> decide +kernel

theorem prices (s k r n m : Bool) :
    bE (k || r) * (vec s n m).1 + upper s k r * (bO (k || r) * (vec s n m).2.2)
      ≤ cost (k || r) * weight s k r n ∧
    upper s k r * (bO (k || r) * (vec s n m).2.2) ≤
      (if (k || r) then 2 else 0.005) * weight s k r n := by
  cases s <;> cases k <;> cases r <;> cases n <;> cases m <;> decide +kernel

theorem cut_bound {a : C → ℚ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ A s K R i) (c : C) :
    cutB U a c ≤ cost (decide (c-1 ∈ K ∪ R)) * P s K R ∧
    a (c-1) * O2B U a c ≤ (if c-1 ∈ K ∪ R then 2 else 0.005) * P s K R := by
  let h := decide (c-1 ∈ K ∪ R)
  have hh : (decide (c-1 ∈ K) || decide (c-1 ∈ R)) = h := by simp [h]
  have hp := prices s (decide (c-1 ∈ K)) (decide (c-1 ∈ R))
    (decide (c ∈ K ∪ R)) (decide (c+1 ∈ K ∪ R))
  rw [hh] at hp
  have hw : W s K R (c-1) = weight s (decide (c-1 ∈ K)) (decide (c-1 ∈ R))
      (decide (c ∈ K ∪ R)) := by simp [W]
  rw [← hw, show (if h then (2:ℚ) else 0.005) = if c-1 ∈ K ∪ R then 2 else 0.005 by simp [h]] at hp
  have he := ends s h (decide (c-1+1 ∈ K ∪ R))
  have e : c + ↑(0+2048 : ℕ) = c-1 := by
    rw [sub_eq_add_neg, show ((0+2048 : ℕ) : C) = -1 by decide]
  have hE := (line_bound s K R a ha hb c (1,0,1) (bE h)
    (by unfold bE; split <;> norm_num) 2048 0 (by rw [e]; exact he.1)).1
  have hO := (line_bound s K R a ha hb c (U,1,1) (bO h)
    (by unfold bO; split <;> norm_num) 2048 0 (by rw [e]; exact he.2)).2.2
  rw [Z3b_std, Nat.cast_zero, add_zero] at hE
  rw [Nat.cast_zero, add_zero] at hO
  have hn := line_nonneg s K R c
  have ht : 0 ≤ (V s K R c).2.2 := (vec_pos _ _ _).2.2
  have ho := mul_le_mul hO (hb (c-1)) (ha _) (mul_nonneg
    (mul_nonneg (show 0 ≤ bO h by unfold bO; split <;> norm_num) hn) ht)
  rw [P_eq s K R c, cutB, O2B, mul_comm (a (c-1))]
  change _ ≤ bE h * lineP s K R c * _ at hE
  change _ ≤ bO h * lineP s K R c * _ * A s K R (c-1) at ho
  constructor
  · refine (add_le_add hE ho).trans ?_
    convert mul_le_mul_of_nonneg_right hp.1 hn using 1 <;> simp only [V, A, h, mul_add, mul_assoc, mul_comm, mul_left_comm]
  · refine ho.trans ?_
    convert mul_le_mul_of_nonneg_right hp.2 hn using 1 <;> simp only [V, A, h, mul_assoc, mul_comm, mul_left_comm]



theorem forced_bound {a : C → ℚ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ A s K R i)
    (cs : List C) (x : C) (hx : x ∉ K ∪ R) :
    forcedB U a cs x ≤ 0.005 * P s K R := by
  have hz : ∀ i, zeroAt a cs i ≤ A s K R i := by
    intro i
    unfold zeroAt
    split
    · exact (ha i).trans (hb i)
    · exact hb i
  simpa only [forcedB, add_sub_cancel_right, if_neg hx] using
    (cut_bound s K R (zeroAt_nonneg ha cs) hz (x+1)).2

theorem product_eq :
    P s K R = q^2049 * rate s ^ K.card * rate s ^ R.card * disc s ^ (starts (K ∪ R)).card := by
  have hu : (univ : Finset C).card = 2049 := by simp
  have he (i : C) : W s K R i = q * (if i ∈ K then rate s else 1) *
      (if i ∈ R then rate s else 1) * (if i ∈ starts (K ∪ R) then disc s else 1) := by
    simp [W, weight, starts, not_or]
  unfold P
  simp only [he, prod_mul_distrib, prod_const, hu]
  rw [prod_ite_mem univ K (fun _ => rate s), prod_ite_mem univ R (fun _ => rate s),
    prod_ite_mem univ (starts (K ∪ R)) (fun _ => disc s)]
  simp only [univ_inter, prod_const]

end
end Dense
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl

import Uniform2754IncompleteSideSweepIsolate
import Uniform2754IncompleteSideDigits
namespace Uniform2754.SideEval.Wide
open Alias29.Radix
variable {w n i k z : ℕ} {f : ℕ → ℕ}

theorem digitVec (hf : ∀ j < n, f j < 2^w) (hi : i < n) :
    digit w i (vec w n f) = f i := by
  have e := digitAt w (vec w n f) i
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod] at e
  exact e.trans (extract _ (by positivity) _ _ hf _ hi)

theorem vecDigit (w n z : ℕ) :
    vec w n (fun j => digit w j z) = z % 2^(n*w) := by
  induction n generalizing z with
  | zero => simp [vec,encode,Nat.mod_one]
  | succ n ih =>
    rw [head,Nat.succ_mul,add_comm (n*w),pow_add,Nat.mod_mul]
    simp only [digitNext,ih]
    rw [add_comm]
    simp [digit]

theorem digitHigh (hz : z < 2^(n*w)) (hi : n ≤ i) : digit w i z = 0 := by
  have h := hz.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right w hi))
  simp [digit,Nat.div_eq_of_lt h]

theorem vecBelow (hk : k ≤ w) (hf : ∀ j < n, f j < 2^k) :
    Below w (2^k) (vec w n f) := by
  have big (j) (hj : j < n) := (hf j hj).trans_le (Nat.pow_le_pow_right (by decide) hk)
  intro j
  by_cases h : j < n
  · rw [digitVec big h]
    exact hf j h
  rw [digitHigh (vecBound big) (by omega)]
  positivity

theorem onesDrop (hw : 0 < w) (le : k ≤ n) :
    ones w n >>> ((n-k)*w) = ones w k := by
  rw [Nat.shiftRight_eq_div_pow,onesEq w n hw,onesEq w k hw]
  generalize e : n-k = d
  rw [show n = k+d by omega]
  clear e le
  induction d with
  | zero => simp
  | succ d ih =>
    rw [←add_assoc,head,Nat.succ_mul,add_comm (d*w),pow_add,←Nat.div_div_eq_div_mul]
    rw [Nat.mul_add_div (by positivity : 0 < (2:ℕ)^w)]
    rw [Nat.div_eq_of_lt (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hw.ne'),add_zero]
    exact ih

def guard (w n k z : Nat) := Nat.beq (Nat.land z (ones w n * (2^k-1))) z

theorem guardIff (hw : 0 < w) (hk : k ≤ w) :
    guard w n k z = true ↔ z < 2^(n*w) ∧ Below w (2^k) z := by
  have mask : ones w n * (2^k-1) = vec w n (fun _ => 2^k-1) := by
    rw [onesEq w n hw,mul_comm,times]
    simp
  have hm (j : ℕ) (_ : j < n) : 2^k-1 < 2^w :=
    (Nat.sub_lt (by positivity) (by decide : 0 < (1:ℕ))).trans_le
      (Nat.pow_le_pow_right (by decide) hk)
  rw [guard,Nat.beq_eq]
  change z &&& (ones w n * (2^k-1)) = z ↔ _
  rw [mask]
  constructor
  · intro h
    have lim : z < 2^(n*w) := calc
      z = z &&& vec w n (fun _ => 2^k-1) := h.symm
      _ ≤ _ := Nat.and_le_right
      _ < _ := vecBound hm
    refine ⟨lim,?_⟩
    have e := (vecDigit w n z).trans (Nat.mod_eq_of_lt lim)
    have hz (j) (_ : j < n) : digit w j z < 2^w := Nat.mod_lt _ (by positivity)
    rw [←e,band hz hm] at h
    rw [←e,←h]
    apply vecBelow hk
    intro i _
    exact Nat.and_lt_two_pow _ (Nat.sub_lt (by positivity) (by decide : 0 < (1:ℕ)))
  rintro ⟨lim,small⟩
  have e := (vecDigit w n z).trans (Nat.mod_eq_of_lt lim)
  have hz (j) (_ : j < n) : digit w j z < 2^w := Nat.mod_lt _ (by positivity)
  conv_lhs => lhs; rw [←e]
  rw [band hz hm]
  refine Eq.trans (same ?_) e
  intro i _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (small i)]

#print axioms guardIff

#print axioms vecDigit
#print axioms onesDrop
variable {t scale work idx x y : ℕ}

theorem seedEq (hw : 0 < w) : scale * ones w t = vec w t (fun _ => scale) := by
  rw [onesEq w t hw,times]
  simp

theorem guardSeed (hw : 0 < w) (hk : work ≤ w) (small : scale < 2^work) :
    guard w t work (scale * ones w t) = true := by
  rw [guardIff hw hk,seedEq hw]
  refine ⟨vecBound (fun _ _ => small.trans_le (Nat.pow_le_pow_right (by decide) hk)),?_⟩
  exact vecBelow hk (fun _ _ => small)

theorem guardNarrow (hw : 0 < w) (hk : work ≤ w) (le : x ≤ y) (small : Below w (2^work) x)
    (ok : guard w n work y = true) : guard w n work x = true := by
  rw [guardIff hw hk] at ok ⊢
  exact ⟨le.trans_lt ok.1,small⟩

theorem digitSeed (hw : 0 < w) (hi : idx < t) (small : scale < 2^w) :
    digit w idx (scale * ones w t) = scale := by
  rw [seedEq hw]
  exact digitVec (f := fun _ => scale) (fun _ _ => small) hi

open Finset in
theorem shorter {m : ℕ} (le : m ≤ n) (zero : ∀ j, m ≤ j → f j = 0) :
    vec w n f = vec w m f := by
  unfold vec encode
  symm
  apply sum_subset (range_mono le)
  intro i _ hi
  rw [zero i (Nat.le_of_not_gt (fun e => hi (mem_range.mpr e))),zero_mul]

#print axioms guardSeed
end Uniform2754.SideEval.Wide

import Uniform2754RimArithmeticScaleAdaptiveConv
import Mathlib.Data.Int.Basic

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive
open Finset
set_option maxHeartbeats 1500000

def raw (a b : Seq) (n : ℕ) : ℤ := ∑ i ∈ range (n+1), a i * b (n-i)
def tail (a : Seq) : Seq := fun i => a (i+1)
def code (B : ℤ) (a : Seq) : ℕ → ℤ
  | 0 => a 0
  | n+1 => a 0 + B * code B (tail a) n

private theorem raw_succ (a b : Seq) (n : ℕ) :
    raw a b (n+1) = a 0 * b (n+1) + raw (tail a) b n := by
  unfold raw
  rw [sum_range_succ',add_comm]
  simp [tail]

private theorem code_trunc (B : ℤ) (a : Seq) (n : ℕ) :
    code B a (n+1) = code B a n + B^(n+1) * a (n+1) := by
  induction n generalizing a with
  | zero => simp [code,tail]
  | succ n ih =>
    rw [code,show code B a (n+1) = a 0 + B * code B (tail a) n by rfl,ih]
    unfold tail
    ring

private theorem code_raw (B : ℤ) (a b : Seq) (n : ℕ) :
    code B (raw a b) (n+1) =
      a 0 * code B b (n+1) + B * code B (raw (tail a) b) n := by
  induction n with
  | zero => simp [code,tail,raw_succ,show ∀ x y, raw x y 0 = x 0 * y 0 by simp [raw]]; ring
  | succ n ih =>
    rw [code_trunc,ih,code_trunc B b (n+1),code_trunc B (raw (tail a) b) n,raw_succ]
    ring

theorem code_mul (B : ℤ) (a b : Seq) (n : ℕ) :
    B^(n+1) ∣ code B a n * code B b n - code B (raw a b) n := by
  induction n generalizing a with
  | zero => simp [code,raw]
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih (tail a)
    refine ⟨w + code B (tail a) n * b (n+1),?_⟩
    rw [code_raw,code,code_trunc B b n]
    rw [show code B (raw (tail a) b) n =
        code B (tail a) n * code B b n - B^(n+1) * w by omega]
    ring

private theorem small_digit {B x y : ℤ} (h : |x| + |y| < B) (d : B ∣ x-y) : x=y := by
  by_contra ne
  have m := Int.natAbs_le_of_dvd_ne_zero d (sub_ne_zero.mpr ne)
  have e := abs_sub x y
  have l : |x-y| < B := lt_of_le_of_lt e h
  rw [←Int.natCast_natAbs] at l
  omega

theorem decode {B : ℤ} (a b : Seq) (n : ℕ) (hB : 0 < B)
    (bd : ∀ i ≤ n, |a i| + |b i| < B)
    (d : B^(n+1) ∣ code B a n - code B b n) : ∀ i ≤ n, a i = b i := by
  induction n generalizing a b with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst i
    exact small_digit (bd 0 le_rfl) (by simpa [code] using d)
  | succ n ih =>
    rw [code,code,pow_succ'] at d
    have e : a 0 = b 0 := by
      apply small_digit (bd 0 (by omega))
      have z := dvd_trans (dvd_mul_right B (B^(n+1))) d
      rw [show a 0 + B * code B (tail a) n - (b 0 + B * code B (tail b) n) =
          a 0 - b 0 + B * (code B (tail a) n - code B (tail b) n) by ring] at z
      exact (dvd_add_left (dvd_mul_right _ _)).mp z
    rw [e,add_sub_add_left_eq_sub,←mul_sub] at d
    have z := (mul_dvd_mul_iff_left (ne_of_gt hB)).mp d
    rintro (_|i) hi
    · exact e
    · exact ih (tail a) (tail b) (fun k hk => bd _ (by omega)) z i (by omega)

def bounded (n : ℕ) (a : Seq) (A : ℤ) : Bool :=
  (List.range (n+1)).all fun i => decide (|a i| ≤ A)

theorem bounded_le {n : ℕ} {a : Seq} {A : ℤ} (h : bounded n a A = true)
    (i : ℕ) (hi : i ≤ n) : |a i| ≤ A :=
  of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr (by omega)))

theorem raw_bound (n : ℕ) (a b : Seq) (A D : ℤ)
    (ha : bounded n a A = true) (hb : bounded n b D = true) (i : ℕ) (hi : i ≤ n) :
    |raw a b i| ≤ (n+1 : ℤ) * (A*D) := by
  have hA := le_trans (abs_nonneg _) (bounded_le ha 0 (Nat.zero_le _))
  have hD := le_trans (abs_nonneg _) (bounded_le hb 0 (Nat.zero_le _))
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _j ∈ range (i+1), A * D := by
      apply sum_le_sum
      intro j hj
      have := mem_range.mp hj
      rw [abs_mul]
      exact mul_le_mul (bounded_le ha _ (by omega)) (bounded_le hb _ (by omega)) (abs_nonneg _) hA
    _ = (i+1 : ℤ) * (A * D) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by omega) (mul_nonneg hA hD)

def productCheck (n : ℕ) (a b z : Seq) (B A D Z : ℤ) : Bool :=
  decide (0 < B ∧ (n+1 : ℤ) * (A*D) + Z < B) &&
  bounded n a A && bounded n b D && bounded n z Z &&
  decide ((code B a n * code B b n - code B z n) % B^(n+1) = 0)

theorem product_sound (n : ℕ) (a b z : Seq) (B A D Z : ℤ)
    (h : productCheck n a b z B A D Z = true) :
    ∀ i ≤ n, raw a b i = z i := by
  simp only [productCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨pos,lim⟩,ha⟩,hb⟩,hz⟩,hc⟩ := h
  apply decode _ _ _ pos
  · intro i hi
    exact lt_of_le_of_lt (add_le_add (raw_bound n a b A D ha hb i hi) (bounded_le hz i hi)) lim
  · have d := dvd_sub (Int.dvd_of_emod_eq_zero hc) (code_mul B a b n)
    simpa only [sub_sub_sub_cancel_left] using d

#print axioms product_sound
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive

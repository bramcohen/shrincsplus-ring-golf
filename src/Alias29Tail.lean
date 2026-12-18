import Alias29Normalize
namespace Short2755.Primary.RootGame.Alias29.Load
open Windows Distinct CountCert Finset
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

theorem linear (p a : ℚ) (f g : ℕ → ℚ) (n i : ℕ) :
    single p (fun j => f j + a*g j) n i = single p f n i + a*single p g n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [single,ih,ih,single,single]; ring

theorem step (p : ℚ) (f : ℕ → ℚ) (n i : ℕ) :
    single p f (n+1) i = single p (fun j => (1-p)*f j+p*f (j+1)) n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [single,ih,ih,single.eq_2 p (fun j => (1-p)*f j+p*f (j+1))]

theorem chooseMoment (p : ℚ) (n k : ℕ) :
    single p (fun j => j.choose k) n 0 = (n.choose k:ℚ)*p^k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [single]
    | succ k => simp [single]
  | succ n ih =>
    rw [step]
    cases k with
    | zero =>
      simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero]
      have e : (1-p)*1+p*1 = 1 := by ring
      rw [e]
      simpa using ih 0
    | succ k =>
      have e (j : ℕ) : (1-p)*(j.choose (k+1):ℚ)+p*((j+1).choose (k+1):ℚ) =
          (j.choose (k+1):ℚ)+p*(j.choose k:ℚ) := by
        rw [Nat.choose_succ_succ,Nat.cast_add]; ring
      simp only [e]
      rw [linear,ih,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

theorem singleMono (p : ℚ) (hp : Safe p) {f g : ℕ → ℚ} (h : ∀ j, f j ≤ g j) (n i : ℕ) :
    single p f n i ≤ single p g n i := by
  induction n generalizing i with
  | zero => exact h i
  | succ n ih =>
    rw [single,single]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih i) (by linarith [hp.hi]))
      (mul_le_mul_of_nonneg_left (ih _) hp.lo)
theorem finiteSingle (p : ℚ) (f : ℕ → ℚ) (d : ℕ) (hf : ∀ i, d < i → f i = 0) (n i : ℕ) :
    single p f n i = ∑ j ∈ range (d+1), prob n p j * f (i+j) := by
  induction n generalizing i with
  | zero =>
    rw [single, sum_range_succ']
    simp [prob, Nat.choose_eq_zero_of_lt (Nat.succ_pos _)]
  | succ n ih =>
    rw [single, ih, ih]
    have a : prob (n+1) p 0 = (1-p)*prob n p 0 := by
      simp [prob,pow_succ,mul_comm]
    rw [sum_range_succ' (fun j => prob (n+1) p j * f (i+j)),a]
    rw [sum_range_succ' (fun j => prob n p j * f (i+j))]
    rw [sum_range_succ (fun j => prob n p j * f (i+1+j)),hf (i+1+d) (by omega)]
    simp only [mul_zero,add_zero, mul_add, mul_sum]
    rw [add_right_comm, ←sum_add_distrib, mul_assoc (1-p) (prob n p 0)]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [pascal, show i+1+j = i+(j+1) by omega]
    ring

theorem tail (p : ℚ) (hp : Safe p) (f : ℕ → ℚ) (n d : ℕ) (a : ℚ)
    (ha : 0 ≤ a) (hc : ∀ i, d < i → f i ≤ a) :
    single p f n 0 ≤ (∑ j ∈ range (d+1), prob n p j * f j) + a*((n:ℚ)*p)^(d+1)/(d+1).factorial := by
  let g := fun j => if j ≤ d then f j else 0
  have cut : ∀ i, d < i → g i = 0 := fun _ h => if_neg (by omega)
  have h (i : ℕ) : f i ≤ g i + a*(i.choose (d+1):ℚ) := by
    by_cases h : i ≤ d
    · simp [g,h,mul_nonneg ha (Nat.cast_nonneg _)]
    · have hi : (1:ℚ) ≤ i.choose (d+1) := by exact_mod_cast Nat.choose_pos (show d+1 ≤ i by omega)
      rw [show g i = 0 from cut i (by omega),zero_add]
      exact (hc i (by omega)).trans (le_mul_of_one_le_right ha hi)
  refine (singleMono p hp h n 0).trans ?_
  rw [linear,chooseMoment,finiteSingle _ _ d cut]
  apply add_le_add
  · apply le_of_eq
    exact sum_congr rfl fun j hj => by simp [g,show j ≤ d from Nat.le_of_lt_succ (mem_range.mp hj)]
  · have hh : (n.choose (d+1):ℚ) ≤ (n:ℚ)^(d+1) / (d+1).factorial := Nat.choose_le_pow_div _ _
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (pow_nonneg hp.lo _)) ha).trans_eq ?_
    rw [mul_pow]; ring
#print axioms tail
end
end Short2755.Primary.RootGame.Alias29.Load

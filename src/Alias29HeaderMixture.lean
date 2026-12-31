import Alias29HeaderLoad
namespace Alias29.Header.Price
open Short2755 Short2755.Primary Short2755.Windows Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.Load Short2755.Primary.RootGame.Distinct
open Short2755.Primary.RootGame.CountCert Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

theorem exactSum (p : ℚ) (f : ℕ → ℚ) (q : ℕ) :
    (∑ i ∈ range (q+1), p^i*(1-p)^(q-i)*(q.choose i:ℚ)*f i) = single p f q 0 := by
  let g := fun j => if j ≤ q then f j else 0
  have cut (i : ℕ) (hi : q < i) : g i = 0 := if_neg (not_le.mpr hi)
  have h (n i : ℕ) (hi : n+i ≤ q) : single p g n i = single p f n i := by
    induction n generalizing i with
    | zero => simp [single,g,show i ≤ q by omega]
    | succ n ih => rw [single,single,ih i (by omega),ih (i+1) (by omega)]
  rw [← h q 0 (by omega),finiteSingle _ _ q cut]
  apply sum_congr rfl
  intro i hi
  have hl : i ≤ q := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [zero_add,show g i = f i from if_pos hl,prob]
  ring

def active : ℚ := 7/2048
theorem mixBound (q : ℕ) (f : ℕ → ℚ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (h0 : f 0 = 0) (h1 : f 1 = 2320/7282800) (h2 : f 2 = 398525632/51999192000)
    (h3 : f 3 = 13860051953680/371274230880000) :
    (∑ i ∈ range (q+1), active^i*(1-active)^(q-i)*(q.choose i:ℚ)*f i)
      ≤ guardTop q / (guardBot:ℚ) := by
  let g := fun j => if j ≤ 3 then f j else 0
  have cut (i : ℕ) (hi : 3 < i) : g i = 0 := if_neg (not_le.mpr hi)
  have hp : 0 ≤ active := by decide +kernel
  have hr : 0 ≤ 1-active := by decide +kernel
  have h (n i : ℕ) : single active f n i ≤
      single active (fun j => g j + 1*(j.choose 4:ℚ)) n i := by
    induction n generalizing i with
    | zero =>
      rw [single,single]
      by_cases hi : i ≤ 3
      · rw [show g i = f i from if_pos hi];simp
      · have hu : (1:ℚ) ≤ i.choose 4 := by exact_mod_cast Nat.choose_pos (show 4 ≤ i by omega)
        rw [cut i (by omega),zero_add,one_mul]
        exact (hf i).2.trans hu
    | succ n ih =>
      rw [single,single]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _) hr) (mul_le_mul_of_nonneg_left (ih _) hp)
  rw [exactSum]
  refine (h q 0).trans ?_
  rw [linear,chooseMoment,finiteSingle _ _ 3 cut]
  have he : ∀ i, prob q active i * g (0+i) ≤ (q.choose i : ℚ)*active^i * f i := by
    intro i
    have a : g (0+i) ≤ f i := by
      simp only [g,zero_add];split <;> first | exact le_rfl | exact (hf _).1
    have u := pow_le_one₀ hr (show 1-active ≤ 1 by linarith) (n:=q-i)
    unfold prob
    apply le_trans (mul_le_mul_of_nonneg_left a (mul_nonneg (by positivity) (pow_nonneg hr _)))
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) u) (hf _).1
  refine (add_le_add (sum_le_sum (fun i _ => he i)) le_rfl).trans_eq ?_
  simp only [sum_range_succ,sum_range_zero,h0,h1,h2,h3,guardTop,guardBot,D,active,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring
#print axioms mixBound
end
end Alias29.Header.Price

-- rss41003

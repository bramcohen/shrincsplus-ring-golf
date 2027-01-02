import Uniform2754ChainScalarProofLayout
namespace Uniform2754.ChainScalarProof
open Short2755.Primary.RootGame.Alias29.Reentry.Partial Finset
open _root_.Alias29
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
section
theorem egBinom (n : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ h ∈ range n, eg x h * ∑ i ∈ range (h+1), (h.choose i:ℚ)*f i (h-i)) =
    ∑ i ∈ range n, eg x i * ∑ j ∈ range (n-i), eg x j * f i j := by
  simp only [mul_sum]
  rw [←triangular n (fun i j => eg x i * (eg x j * f i j))]
  refine sum_congr rfl fun h _ => sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have e : (h.factorial : ℚ) = h.choose i * (i.factorial : ℚ) * (h-i).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi').symm
  have cp : (0 : ℚ) < h.choose i := by exact_mod_cast Nat.choose_pos hi'
  unfold eg
  rw [e, show x^h = x^i*x^(h-i) by rw [←pow_add,Nat.add_sub_of_le hi']]
  field_simp

def terminal (d i l : ℕ) :=
  ∑ a ∈ range 5, (i.choose a:ℚ) *
    ∑ b ∈ range (l+1), (l.choose b:ℚ) *
      (if a+b ≤ 4 then merged a b * (polyPrice (l-b) d:ℚ) else 0)

theorem terminalNN (d i l : ℕ) : 0 ≤ terminal d i l := by
  unfold terminal merged
  apply sum_nonneg
  intro a _
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro b _
  split <;> positivity

theorem guardCost (d i n : ℕ) (hn : n ≤ 78) :
    (∑ l ∈ range n, eg x l * terminal d i l) ≤ (1/25:ℚ)^d * guard i := by
  have hx := xp
  have helper (N : ℕ) (hN : N ≤ 78) :
      (∑ j ∈ range N, eg x j * (polyPrice j d:ℚ)) ≤ (1/25:ℚ)^d := by
    apply le_trans _ (layoutWays d N hN)
    apply sum_le_sum
    intro j _
    rw [eg,polyPrice,←waysEq8 j d j le_rfl,Nat.cast_mul]
    apply le_of_eq
    field_simp
  rw [guard_eq,mul_sum]
  unfold terminal
  simp_rw [mul_sum (range 5)]
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  simp_rw [mul_left_comm (eg x _) (i.choose a:ℚ),←mul_sum]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [egBinom n (fun b j => if a+b ≤ 4 then merged a b * (polyPrice j d:ℚ) else 0),mul_sum]
  apply le_trans (b:=∑ b ∈ range n, if b < 5-a then (1/25:ℚ)^d * (merged a b * x^b / b.factorial) else 0)
  · apply sum_le_sum
    intro b _
    by_cases h : a+b ≤ 4
    · simp only [h,if_true,show b < 5-a by omega]
      simp_rw [mul_left_comm (eg x _) (merged a b),←mul_sum]
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (helper (n-b) (by omega))
        (show 0 ≤ merged a b by unfold merged; positivity)) (egNN b))
      unfold eg
      exact le_of_eq (by ring)
    simp [h,show ¬ b < 5-a by omega]
  rw [←sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun b hb => mem_range.mpr (mem_filter.mp hb).2
  intro b _ _
  unfold merged
  positivity
#print axioms guardCost
end

theorem deltaSum {α : Type} (s : Finset α) (f : α → ℕ → ℚ) (d : ℕ) :
    delta8 (fun i => ∑ a ∈ s, f a i) d = ∑ a ∈ s, delta8 (f a) d := by
  induction d generalizing f with
  | zero => simp [delta8]
  | succ d ih =>
    rw [delta8]
    simp_rw [←sum_sub_distrib]
    exact ih (fun a i => f a (i+1)-f a i)

theorem deltaMul (c : ℚ) (f : ℕ → ℚ) (d : ℕ) :
    delta8 (fun i => c*f i) d = c*delta8 f d := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    rw [delta8,delta8]
    simp_rw [←mul_sub]
    exact ih _

theorem deltaTwice (f : ℕ → ℚ) (m n : ℕ) :
    delta8 (fun d => delta8 (fun i => f (d+i)) n) m = delta8 f (m+n) := by
  induction n generalizing f with
  | zero => simp [delta8]
  | succ n ih =>
    rw [←Nat.add_assoc,delta8]
    simpa only [delta8, Nat.add_assoc] using ih (fun d => f (d+1)-f d)

theorem terminalDiff (d i l : ℕ) :
    delta8 (fun z => terminal z i l) d = terminalPrice8 d i l := by
  unfold terminal terminalPrice8
  simp_rw [deltaSum, deltaMul]
  have e (a b : ℕ) :
      delta8 (fun z => if a+b ≤ 4 then merged a b * (polyPrice (l-b) z:ℚ) else 0) d =
      grade8 d (l-b,a,b) := by
    unfold grade8
    by_cases h : a+b ≤ 4
    · simp only [h, if_true, deltaMul]; rw [mul_comm]
    have z : delta8 (fun _ => 0) d = 0 := by
      induction d with
      | zero => rfl
      | succ d ih => simpa [delta8] using ih
    simp [h,z]
  simp_rw [deltaSum, deltaMul, e, mul_sum, ←mul_assoc]
  let f := fun a => ∑ b ∈ range (l+1), (i.choose a:ℚ) * l.choose b * grade8 d (l-b,a,b)
  change (∑ a ∈ range 5, f a) = ∑ a ∈ range (i+1), f a
  by_cases h : 5 ≤ i+1
  · apply sum_subset (range_mono h)
    intro a _ ha
    simp only [mem_range] at ha
    apply sum_eq_zero
    intro b _
    simp [grade8, show ¬ a+b ≤ 4 by omega]
  symm
  apply sum_subset (range_mono (by omega))
  intro a _ ha
  simp only [mem_range] at ha
  simp [f,Nat.choose_eq_zero_of_lt (show i < a by omega)]
#print axioms terminalDiff
end
end Uniform2754.ChainScalarProof

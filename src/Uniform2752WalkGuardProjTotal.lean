import Uniform2752WalkGuardSums
import Uniform2752WalkGuardCube16B1
import Uniform2752WalkGuardFeed
import Uniform2754ChainWarmProofTraceLight
import Uniform2752WalkGuardReindex
namespace WarmCore.Intake.Light
section
open Finset Token

theorem peakN_le (f : Nat → Nat) (m : Nat) : peakN f m ≤ ∑ t ∈ range m, f t := by
  induction m with
  | zero => simp [peakN]
  | succ m ih =>
    rw [peakN, Finset.sum_range_succ]
    exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_add_right _ _), Nat.le_add_left _ _⟩

theorem bound_eq_sum (v L : Nat) :
    WarmCore.Packet.bound v L =
      ∑ j ∈ range (L + 1), (amount v (2 * j) + (if j = L then 0 else amount v (2 * j + 1))) := by
  unfold WarmCore.Packet.bound WarmCore.Packet.entries
  simp only [acc_eq, one_pow, mul_one]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = L
  · simp [hj]
  · simp [hj]

theorem top_sum_le (D : WarmCore.Cube) (l n : Nat) :
    ∑ j ∈ range (l + n + 1), top D l n j ≤ packetSum D l n := by
  have h1 : ∀ j, top D l n j ≤ ∑ t ∈ range (n + 1),
      (amount (D (l + n) n t) (2 * j) +
        (if j = l + n then 0 else amount (D (l + n) n t) (2 * j + 1))) := fun j =>
    peakN_le _ _
  refine Nat.le_trans (Finset.sum_le_sum (fun j _ => h1 j)) ?_
  rw [Finset.sum_comm]
  unfold packetSum
  rw [acc_eq]
  apply Nat.le_of_eq
  apply Finset.sum_congr rfl
  intro t _
  rw [bound_eq_sum]
end
section
open Polynomial

theorem chooseN_eq (n k : Nat) : chooseN n k = n.choose k := by
  induction k with
  | zero => simp [chooseN]
  | succ k ih =>
    rw [chooseN, ih]
    exact Nat.div_eq_of_eq_mul_left (Nat.succ_pos k) (Nat.choose_succ_right_eq n k).symm

theorem share_coeff (m n : Nat) :
    ∑ h ∈ Finset.range (n + 1), share m h (n - h) =
      ((1 + 4 * X : ℕ[X]) ^ (min m 2) * (1 + 2 * X) ^ (m - min m 2)).coeff n := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro h _
  simp only [share, coeff_four_pow, coeff_two_pow, chooseN_eq]

theorem share_sum_le (m n : Nat) :
    ∑ h ∈ Finset.range (n + 1), share m h (n - h) ≤ m.choose n * 4 ^ n := by
  rw [share_coeff]
  have d : Dom ((1 + 4 * X : ℕ[X]) ^ (min m 2) * (1 + 2 * X) ^ (m - min m 2))
      ((1 + 4 * X : ℕ[X]) ^ m) := by
    have e : (1 + 4 * X : ℕ[X]) ^ m =
        (1 + 4 * X : ℕ[X]) ^ (min m 2) * (1 + 4 * X) ^ (m - min m 2) := by
      rw [← pow_add]
      congr 1
      omega
    rw [e]
    exact (Dom.refl _).mul (lin_two.pow _)
  exact Nat.le_trans (d n) (Nat.le_of_eq (coeff_four_pow m n))
end
section
open Finset Token

theorem addN_eq (f : Nat → Nat) (n : Nat) : addN f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [addN]
  | succ n ih => rw [addN, ih, Finset.sum_range_succ]

/-- The degree split `(h, y)` regrouped by the total degree `n = h + y`. -/
theorem split_le (m a b N : Nat) (hN : ∀ h y, h < a → y < b → h + y < 26 → h + y ≤ N) (P : Nat → Nat) :
    ∑ h ∈ range a, ∑ y ∈ range b, (if h + y < 26 then share m h y * P (h + y) else 0) ≤
      ∑ n ∈ range (N + 1), ∑ h ∈ range (n + 1), share m h (n - h) * P n := by
  have e : ∑ h ∈ range a, ∑ y ∈ range b,
      (if h + y < 26 then share m h y * P (h + y) else 0) =
      ∑ x ∈ range a ×ˢ range b, (if x.1 + x.2 < 26 then share m x.1 x.2 * P (x.1 + x.2) else 0) :=
    (Finset.sum_product (range a) (range b)
      (fun x => if x.1 + x.2 < 26 then share m x.1 x.2 * P (x.1 + x.2) else 0)).symm
  rw [e, ← Finset.sum_filter]
  have e2 : ∑ n ∈ range (N + 1), ∑ h ∈ range (n + 1), share m h (n - h) * P n =
      ∑ p ∈ (range (N + 1) ×ˢ range (N + 1)).filter (fun p => p.2 ≤ p.1),
        share m p.2 (p.1 - p.2) * P p.1 := by
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro n hn
    have hn' := Finset.mem_range.mp hn
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext h
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [e2]
  refine sum_le_of_injOn _ _ (fun x => (x.1 + x.2, x.1)) ?_ ?_ _ _ ?_
  · rintro ⟨h, y⟩ _ ⟨h', y'⟩ _ e
    simp only [Prod.mk.injEq] at e ⊢
    omega
  · rintro ⟨h, y⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    have := hN h y hx.1.1 hx.1.2 hx.2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · rintro ⟨h, y⟩ hx
    simp only [Nat.add_sub_cancel_left]
    exact Nat.le_refl _

theorem proj_col (q l W : Nat) (hl : l ≤ q) (hq : q ≤ 28) (V : WarmCore.Cube) (hcube : CubeAt V l) :
    ∑ j ∈ range (q + 1), (∑ h ∈ range (min (q - l) 2 + 1), ∑ y ∈ range (q - l - min (q - l) 2 + 1),
      (if h + y < 26 ∧ j ≤ l + (h + y) then W * share (q - l) h y * top V l (h + y) j else 0)) ≤
      W * 2 ^ 500 := by
  rw [Finset.sum_comm]
  have step : ∀ h ∈ range (min (q - l) 2 + 1),
      ∑ j ∈ range (q + 1), (∑ y ∈ range (q - l - min (q - l) 2 + 1),
        (if h + y < 26 ∧ j ≤ l + (h + y) then W * share (q - l) h y * top V l (h + y) j else 0)) =
      ∑ y ∈ range (q - l - min (q - l) 2 + 1), ∑ j ∈ range (q + 1),
        (if h + y < 26 ∧ j ≤ l + (h + y) then W * share (q - l) h y * top V l (h + y) j else 0) :=
    fun h _ => Finset.sum_comm
  rw [Finset.sum_congr rfl step]
  have hy : ∀ h ∈ range (min (q - l) 2 + 1), ∀ y ∈ range (q - l - min (q - l) 2 + 1),
      ∑ j ∈ range (q + 1),
        (if h + y < 26 ∧ j ≤ l + (h + y) then W * share (q - l) h y * top V l (h + y) j else 0) ≤
      W * (if h + y < 26 then share (q - l) h y * packetSum V l (h + y) else 0) := by
    intro h hh y hy
    have hh' := Finset.mem_range.mp hh
    have hy' := Finset.mem_range.mp hy
    by_cases h26 : h + y < 26
    · simp only [h26, true_and, if_true]
      rw [← Finset.sum_filter, ← Finset.mul_sum, Nat.mul_assoc]
      refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
      refine Nat.le_trans (Finset.sum_le_sum_of_subset ?_) (top_sum_le V l (h + y))
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · refine Nat.le_trans (Nat.le_of_eq (Finset.sum_eq_zero ?_)) (Nat.zero_le _)
      intro j _
      simp only [h26, false_and, if_false]
  have h2 : ∀ h ∈ range (min (q - l) 2 + 1),
      ∑ y ∈ range (q - l - min (q - l) 2 + 1), ∑ j ∈ range (q + 1),
        (if h + y < 26 ∧ j ≤ l + (h + y) then W * share (q - l) h y * top V l (h + y) j else 0) ≤
      W * ∑ y ∈ range (q - l - min (q - l) 2 + 1),
        (if h + y < 26 then share (q - l) h y * packetSum V l (h + y) else 0) := by
    intro h hh
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (hy h hh)
  refine Nat.le_trans (Finset.sum_le_sum h2) ?_
  rw [← Finset.mul_sum]
  refine Nat.mul_le_mul_left _ ?_
  have hsplit := split_le (q - l) (min (q - l) 2 + 1) (q - l - min (q - l) 2 + 1) (min 25 (28 - l))
    (fun h y hh hy h26 => by omega) (fun n => packetSum V l n)
  refine Nat.le_trans hsplit ?_
  have hc := hcube
  simp only [CubeAt, cubeSum, acc_eq, comb_eq] at hc
  refine Nat.le_trans ?_ hc
  apply Finset.sum_le_sum
  intro n hn
  rw [← Finset.sum_mul]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (share_sum_le (q - l) n)) ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_choose n (by omega)))

theorem proj_total (q : Nat) (V : WarmCore.Cube) (w : Nat → Nat) (hq : q ≤ 28)
    (hcube : ∀ l, l ≤ 28 → CubeAt V l) :
    ∑ j ∈ range (q + 1), projection q 26 V w j ≤ (∑ l ∈ range (q + 1), w l) * 2 ^ 500 := by
  unfold projection
  simp only [addN_eq]
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro l hl
  have hl' := Finset.mem_range.mp hl
  exact proj_col q l (w l) (by omega) hq V (hcube l (by omega))
end
end WarmCore.Intake.Light

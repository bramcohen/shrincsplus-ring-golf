import Uniform2752WalkGuardTopSum
import Uniform2752WalkGuardShare
import Uniform2752WalkGuardReindex

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §4.2 of the note Uniform2754WorkerThreeWalkGuard: the old entries are projected to the
later columns by `projection`. Summed over all targets `j`, one source column `l` of weight `w l`
contributes at most `w l · 2^500`: the targets add up to `packetSum V l n` through `top_sum_le`, the
splitting of the `n = h + y` degrees is bounded by `share_sum_le`, and the sum over `n` is
inequality (2) at `l` (`proj_col`). Hence `proj_total`:
`∑_{j ≤ q} projection q 26 V w j ≤ (∑_{l ≤ q} w l) · 2^500`. -/
namespace WarmCore.Intake.Light
open Finset Token

theorem addN_eq (f : Nat → Nat) (n : Nat) : addN f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [addN]
  | succ n ih => rw [addN, ih, Finset.sum_range_succ]

/-- The degree split `(h, y)` regrouped by the total degree `n = h + y`. -/
theorem split_le (m a b N : Nat) (hN : ∀ h y, h < a → y < b → h + y ≤ N) (P : Nat → Nat) :
    ∑ h ∈ range a, ∑ y ∈ range b, (if h + y < 26 then share m h y * P (h + y) else 0) ≤
      ∑ n ∈ range (N + 1), ∑ h ∈ range (n + 1), share m h (n - h) * P n := by
  have e : ∑ h ∈ range a, ∑ y ∈ range b,
      (if h + y < 26 then share m h y * P (h + y) else 0) =
      ∑ x ∈ range a ×ˢ range b, (if x.1 + x.2 < 26 then share m x.1 x.2 * P (x.1 + x.2) else 0) :=
    (Finset.sum_product (range a) (range b)
      (fun x => if x.1 + x.2 < 26 then share m x.1 x.2 * P (x.1 + x.2) else 0)).symm
  rw [e]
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
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx
    have := hN h y hx.1 hx.2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · rintro ⟨h, y⟩ hx
    by_cases h26 : h + y < 26
    · simp only [if_pos h26, Nat.add_sub_cancel_left]
      exact Nat.le_refl _
    · simp only [if_neg h26]
      exact Nat.zero_le _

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
    (fun h y hh hy => by omega) (fun n => packetSum V l n)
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

#print axioms proj_col
#print axioms proj_total
end WarmCore.Intake.Light

import Uniform2754HighSourceOrderedEventOrdLineSliceK4

/-! Three component bounds for a dense line. A quiet site immediately
before a heavy site earns a factor 0.193 or 0.22. The other weights only count
the two kinds of hits, so their product is independent of the cut. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
namespace Dense
open Finset
noncomputable section
local notation "C" => ZMod 2049
local notation "U" => (8628 / 100000 : ℚ)
set_option maxHeartbeats 1000000

abbrev Vec := ℚ × ℚ × ℚ
abbrev rate (s : Bool) : ℚ := if s then 46904/10000 else 53834/10000
abbrev cap (s : Bool) : ℚ := if s then 458503/100000 else 5280879/1000000
abbrev bg : ℚ := 17/1000000
abbrev q : ℚ := 100000004/100000000
def disc (s : Bool) : ℚ := if s then 22/100 else 193/1000

def vec (s heavy next : Bool) : Vec :=
  if heavy then
    if next then
      if s then (1.28*0.1053, 1.28*0.9776, 1.28)
      else (1.28*0.10245, 1.28*0.9811, 1.28)
    else ((if s then 0.217 else 0.19), 1, 1.22)
  else (1, 0.024, 1.00002)

def weight (s k r next : Bool) : ℚ :=
  q * (if k then rate s else 1) * (if r then rate s else 1) *
    (if !(k || r) && next then disc s else 1)

def upper (s k r : Bool) : ℚ :=
  if k && r then 2 * cap s else if k || r then cap s else bg

abbrev stepOK (a w : ℚ) (v t : Vec) : Prop :=
  t.1 + U * a * t.2.1 ≤ w*v.1 ∧ a*t.2.2 ≤ w*v.2.1 ∧ t.1 + a*t.2.2 ≤ w*v.2.2

theorem local_step (s k r n m : Bool) :
    stepOK (upper s k r) (weight s k r n) (vec s (k || r) n) (vec s n m) := by
  cases s <;> cases k <;> cases r <;> cases n <;> cases m <;> decide +kernel

theorem vec_pos (s h n : Bool) :
    0 ≤ (vec s h n).1 ∧ 0 ≤ (vec s h n).2.1 ∧ 0 ≤ (vec s h n).2.2 := by
  cases s <;> cases h <;> cases n <;> decide +kernel

theorem wt_pos (s k r n : Bool) : 0 < weight s k r n := by
  cases s <;> cases k <;> cases r <;> cases n <;> decide +kernel

def starts (H : Finset C) := univ.filter fun i => i ∉ H ∧ i+1 ∈ H

variable (s : Bool) (K R : Finset C)

def V (i : C) := vec s (decide (i ∈ K ∪ R)) (decide (i+1 ∈ K ∪ R))
def W (i : C) := weight s (decide (i ∈ K)) (decide (i ∈ R)) (decide (i+1 ∈ K ∪ R))
def P : ℚ := ∏ i, W s K R i
def A (i : C) := upper s (decide (i ∈ K)) (decide (i ∈ R))

theorem step_le (i : C) {a : ℚ} (ha : a ≤ A s K R i) :
    stepOK a (W s K R i) (V s K R i) (V s K R (i+1)) := by
  have hl := local_step s (decide (i ∈ K)) (decide (i ∈ R))
    (decide (i+1 ∈ K ∪ R)) (decide (i+1+1 ∈ K ∪ R))
  have hx : (decide (i ∈ K) || decide (i ∈ R)) = decide (i ∈ K ∪ R) := by simp
  rw [hx] at hl
  change stepOK (A s K R i) (W s K R i) (V s K R i) (V s K R (i+1)) at hl
  have hv : 0 ≤ (V s K R (i+1)).2.1 ∧ 0 ≤ (V s K R (i+1)).2.2 := (vec_pos _ _ _).2
  have h := mul_le_mul_of_nonneg_right ha hv.2
  exact ⟨le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (by norm_num : 0 ≤ U)) hv.1)) hl.1,
    h.trans hl.2.1, (add_le_add le_rfl h).trans hl.2.2⟩

abbrev bounded (x : Vec) (p : ℚ) (v : Vec) : Prop :=
  x.1 ≤ p*v.1 ∧ x.2.1 ≤ p*v.2.1 ∧ x.2.2 ≤ p*v.2.2

theorem line_bound (a : C → ℚ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ A s K R i)
    (c : C) (b : Vec) (d : ℚ) (hd : 0 ≤ d) (m i : ℕ)
    (h : bounded b d (V s K R (c + ↑(i+m)))) :
    bounded (Z3b U (fun j => a (c + ↑j)) b m i)
      (d * Pf (fun j => W s K R (c + ↑j)) m i) (V s K R (c + ↑i)) := by
  induction m generalizing i with
  | zero => simpa only [Z3b, Pf, mul_one, Nat.add_zero] using h
  | succ m ih =>
    have hi := ih (i+1) (by rw [show i+1+m = i+m.succ by omega]; exact h)
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at hi
    have hs := step_le s K R (c + ↑i) (hb _)
    have hp : 0 ≤ d * Pf (fun j : ℕ => W s K R (c + ↑j)) m (i+1) := by
      rw [Pf_eq_prod]
      exact mul_nonneg hd (prod_nonneg fun _ _ => (wt_pos _ _ _ _).le)
    have ho := mul_le_mul_of_nonneg_left hi.2.2 (ha (c + ↑i))
    have he := mul_le_mul_of_nonneg_left hi.2.1
      (mul_nonneg (by norm_num : 0 ≤ U) (ha (c + ↑i)))
    rw [Z3b, Pf]
    refine ⟨(add_le_add hi.1 he).trans ?_, ho.trans ?_, (add_le_add hi.1 ho).trans ?_⟩
    · convert mul_le_mul_of_nonneg_left hs.1 hp using 1 <;> ring
    · convert mul_le_mul_of_nonneg_left hs.2.1 hp using 1 <;> ring
    · convert mul_le_mul_of_nonneg_left hs.2.2 hp using 1 <;> ring

end
end Dense
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl

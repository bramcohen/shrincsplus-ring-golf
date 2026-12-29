import RetainDots2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots
open Finset
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open RetainPacked2752.Products
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem local_shift (f g : ℕ → ℕ) (n k x : ℕ)
    (eq : ∀ y, x ≤ y → y ≤ x+n → f y = g y) :
    sleepy f n k x = sleepy g n k x := by
  induction n generalizing k x with
  | zero => exact eq x le_rfl (by omega)
  | succ n ih =>
    rw [sleepy, sleepy g, ih (k-1) x (fun y lo hi => eq y lo (by omega)),
      ih (k-1) (x+1) (fun y lo hi => eq y (by omega) (by omega))]

theorem sum_shift (m : ℕ) (c r : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (n k x : ℕ) :
    sleepy (fun y => ∑ j ∈ range m, c j * f j (y+r j)) n k x =
      ∑ j ∈ range m, c j * sleepy (f j) n k (x+r j) := by
  induction n generalizing k x with
  | zero => simp [sleepy]
  | succ n ih =>
    rw [sleepy, ih, ih, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [sleepy (f j) (n+1), show x+1+r j = x+r j+1 by omega]
    ring

theorem compose_hot (f : ℕ → ℕ) (n k m x : ℕ) (hk : k ≤ n) :
    sleepy (sleepy f m m) n k x = sleepy f (n+m) (k+m) x := by
  induction n generalizing k x with
  | zero =>
    have : k = 0 := by omega
    simp [this, sleepy]
  | succ n ih =>
    rw [show n+1+m = n+m+1 by omega]
    cases k with
    | zero =>
      rw [zero_add, cold f (n+m) m x (by omega)]
      simp [sleepy, ih 0 x (by omega),
        ih 0 (x+1) (by omega), zero_add]
    | succ k =>
      have h : k ≤ n := by omega
      rw [show k+1+m = k+m+1 by omega]
      simp [sleepy, ih k x h, ih k (x+1) h]

theorem sum_fixed (m : ℕ) (c : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (n k x : ℕ) :
    sleepy (fun y => ∑ j ∈ range m, c j * f j y) n k x =
      ∑ j ∈ range m, c j * sleepy (f j) n k x := by
  simpa only [Nat.add_zero] using sum_shift m c (fun _ => 0) f n k x

theorem sum_plain (m : ℕ) (f : ℕ → ℕ → ℕ) (n k x : ℕ) :
    sleepy (fun y => ∑ j ∈ range m, f j y) n k x =
      ∑ j ∈ range m, sleepy (f j) n k x := by
  simpa only [one_mul] using sum_fixed m (fun _ => 1) f n k x

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots

import Uniform2754ChainWarmProofForward

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Forward
open Finset
set_option autoImplicit false

def substitute (a b : ℚ) (X : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | d+1, i => X i + b * X (i+1) - a * substitute a b X d (i+1)

theorem one_age (a : ℚ) (G : ℕ → ℚ) (i : ℕ) :
    lift 1 a G i = G i + a * G (i+1) := by
  simpa only [liftZero] using liftSucc 0 a G i

theorem lift_cut (a : ℚ) (G : ℕ → ℚ) (k : ℕ)
    (cut : ∀ j, k ≤ j → G j = 0) (n i : ℕ) (hi : k ≤ i) :
    lift n a G i = 0 := by
  unfold lift scan
  exact sum_eq_zero fun j _ => by rw [cut (i+j) (by omega), mul_zero]

theorem substitute_eq (a b : ℚ) (G : ℕ → ℚ) (k : ℕ)
    (cut : ∀ j, k ≤ j → G j = 0) (d i : ℕ) (fit : k ≤ i+d) :
    substitute a b (lift 1 a G) d i = lift 1 b G i := by
  induction d generalizing i with
  | zero => exact (lift_cut b G k cut 1 i (by omega)).symm
  | succ d ih =>
    rw [substitute, ih (i+1) (by omega)]
    simp only [one_age]
    ring

theorem age_scan (C D M : ℕ) (r : ℚ) (F : ℕ → ℚ) (i : ℕ) :
    dualScan (D+M) M (fun j _ => scan C (Cohorts.unit C r) (fun l => F (i+j+l))) =
      lift M 4 (lift D 2 (lift C r F)) i := by
  simp only [dualScan, lift, scan, Nat.add_sub_cancel, Nat.add_assoc]

theorem age_free_step (C D : ℕ) (r : ℚ) (F : ℕ → ℚ) (k : ℕ)
    (cut : ∀ j, k ≤ j → F j = 0) (i : ℕ) :
    substitute r 2 (lift D 2 (lift (C+1) r F)) (k-i) i =
      lift (D+1) 2 (lift C r F) i := by
  have c : ∀ j, k ≤ j → lift D 2 (lift C r F) j = 0 :=
    lift_cut 2 _ k (lift_cut r F k cut C) D
  have eq := substitute_eq r 2 _ k c (k-i) i (by omega)
  rw [liftSwap 1 D r 2, liftPlus 1 C, liftPlus 1 D, Nat.add_comm 1 C, Nat.add_comm 1 D] at eq
  exact eq

#print axioms one_age
#print axioms lift_cut
#print axioms substitute_eq
#print axioms age_scan
#print axioms age_free_step

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Forward

import Uniform2754ChainLateProofSatRec
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Contacts Paths Finset Batch
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

theorem ceilLE {x d z : ℕ} (hd : 0 < d) : Packed.upward x d ≤ z ↔ x ≤ z*d := by
  rw [Packed.upward,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hd,Nat.succ_mul]
  omega

/-- The two ceilings in a row need only one linear inequality. -/
theorem roundLE {n charge cost D z : ℕ} (hd : 0 < D) :
    roundUp n (charge + Packed.upward cost D + 12) ≤ z * unitSize n ↔
    (charge+12)*D + cost ≤ z * unitSize n * D := by
  have hu : 0 < unitSize n := by unfold unitSize; positivity
  rw [roundUp, Nat.mul_comm (unitSize n), Nat.mul_le_mul_right_iff hu, ceilLE hu]
  constructor
  · intro h
    have h' := Nat.mul_le_mul_right D (show charge+12+Packed.upward cost D ≤ z * unitSize n by omega)
    rw [Nat.add_mul] at h'
    exact le_trans (Nat.add_le_add_left ((ceilLE hd).mp le_rfl) _) h'
  intro h
  have hh := Nat.le_of_mul_le_mul_right (le_trans (Nat.le_add_right _ _) h) hd
  have hh' : cost ≤ (z*unitSize n-(charge+12))*D := by
    rw [Nat.sub_mul]
    omega
  have := (ceilLE hd).mpr hh'
  omega

theorem rowLE {n charge cost D z w : ℕ} (hd : 0 < D)
    (hc : cost ≤ w * unitSize n)
    (h : Packed.upward ((charge+12)*D) (unitSize n) + w ≤ z * D) :
    roundUp n (charge + Packed.upward cost D + 12) ≤ z * unitSize n := by
  have hu : 0 < unitSize n := by unfold unitSize; positivity
  rw [roundLE hd, mul_right_comm z]
  refine le_trans ?_ (Nat.mul_le_mul_right (unitSize n) h)
  rw [Nat.add_mul _ w (unitSize n)]
  exact Nat.add_le_add ((ceilLE (x := (charge+12)*D) hu).mp le_rfl) hc

#print axioms rowLE

theorem nextSame (n b : ℕ) (Q : Page) (age : ℕ) (w : Window) (j : ℕ) (o : Bool) (s : ℕ) :
    next n b Q age w j o 2 s = next n b Q age w j o 1 s := by
  simp only [next, shift, show Badges.raise 2 = Badges.raise 1 by rfl]

theorem fineLE {u n b : ℕ} {A : Deck} {I Q : Page} {age : ℕ} {i : Bool} {w : Window}
    {v tail z : ℕ} (hb : b ≠ 10) (hd : 0 < Packed.scale u b n 1)
    (lo : low u b n A Q i age w ≤ v * unitSize n)
    (hi : high u b n A Q i w.k (cut b n w.k) ≤ tail * unitSize n)
    (test : Packed.upward ((I.fine i age w+12)*Packed.scale u b n 1) (unitSize n) +
      (v+tail) ≤ z * Packed.scale u b n 1) :
    (advance u b n A I Q).fine i age w ≤ z * unitSize n := by
  simp only [advance, if_neg hb]
  exact rowLE (w := v+tail) hd (by rw [Nat.add_mul v]; exact Nat.add_le_add lo hi) test

theorem poolLE {u n b : ℕ} {A : Deck} {I Q : Page} {i : Bool} {k : ℕ}
    {v z : ℕ} (hb : b ≠ 10) (hd : 0 < Packed.scale u b n 1)
    (hi : high u b n A Q i k 0 ≤ v * unitSize n)
    (test : Packed.upward ((I.pool i k+12)*Packed.scale u b n 1) (unitSize n) +
      v ≤ z * Packed.scale u b n 1) :
    (advance u b n A I Q).pool i k ≤ z * unitSize n := by
  simp only [advance, if_neg hb]
  exact rowLE hd hi test

theorem resultLE (u n : ℕ) (A : ℕ → Deck) (I : ℕ → Page) (z : ℕ → ℕ)
    (roots : ∀ k ≤ n, (run u n A I 10).fine false 3 (origin k) ≤ z k * unitSize n) :
    result u n A I ≤ (∑ k ∈ range (n+1), n.choose k * (u-1)^(n-k) * z k) * unitSize n := by
  rw [result, sum_mul]
  refine sum_le_sum fun k hk => ?_
  rw [Nat.mul_assoc _ (z k)]
  exact Nat.mul_le_mul_left _ (roots k (Nat.le_of_lt_succ (mem_range.mp hk)))

#print axioms fineLE
#print axioms poolLE
#print axioms resultLE
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat

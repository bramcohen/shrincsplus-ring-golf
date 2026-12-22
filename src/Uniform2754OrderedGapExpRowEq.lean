import Uniform2754OrderedGapExpRow
import Uniform2754OrderedGapSeedEq
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}



theorem exp_next (a b start r : ℕ) (hb : 0 < b) :
    Replay.expRow a b start r * a ≤ Replay.expRow a b start (r+1) * (b*(r+1)) := by
  rw [Replay.expRow,Nat.mul_eq,Nat.mul_eq]
  exact book_rounded_ge _ _ (by positivity)

theorem weights_ok (a b n : ℕ) (hb : 0 < b) :
    Directed.ExpTable a b (Replay.weights a b) n :=
  ⟨hb,le_rfl,fun r _ => exp_next a b _ r hb⟩

theorem propagate_ok (n v : ℕ) : Propagation n v (Replay.propagate n v) :=
  ⟨le_rfl,fun r _ => exp_next _ _ _ r (by decide : 0 < 128)⟩

theorem update_ok (f s : ℕ) :
    (f:ℚ)/2^226 + Directed.bill s ≤ (Replay.update f s:ℚ)/2^124 := by
  exact merge_tail (book_rounded_ge _ _ (by decide : 0 < 2^107))

theorem weights_limit (a b : ℕ) (hb : 0 < b) (ha : a ≤ 2*b) (r : ℕ) :
    Replay.weights a b r ≤ 2^125 := by
  unfold Replay.weights
  induction r with
  | zero => rw [Replay.expRow];decide +kernel
  | succ r ih =>
    have h : Replay.expRow a b (2^124) r * a ≤ 2^125 * (b*(r+1)) := by
      cases r with
      | zero =>
        rw [Replay.expRow]
        exact (Nat.mul_le_mul_left _ ha).trans (le_of_eq (by ring))
      | succ j =>
        exact Nat.mul_le_mul ih (ha.trans (by rw [mul_comm];exact Nat.mul_le_mul_left _ (by omega)))
    rw [Replay.expRow,Nat.mul_eq,Nat.mul_eq]
    change (Replay.expRow a b (2^124) r * a + b*(r+1) - 1)/(b*(r+1)) ≤ 2^125
    have d : 0 < b*(r+1) := by positivity
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul d,Nat.succ_mul (2^125)]
    omega

#print axioms weights_limit
#print axioms update_ok
#print axioms propagate_ok

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward

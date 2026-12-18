import Uniform2754OutsideTripleEdgeQuick
import Uniform2754OutsideTripleEdgeLimit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
theorem additive (a b c : ℕ → ℕ) (n : ℕ) (z : ∀ i, a i = b i + 2^64*c i) :
    addUp a n = addUp b n + 2^64 * addUp c n := by
  induction n with
  | zero => simp [addUp]
  | succ n ih => rw [addUp,addUp,addUp,ih,z]; ring

theorem addCap {f : ℕ → ℕ} (N cap : ℕ) (b : ∀ i, f i ≤ N) : addUp f cap ≤ N * cap := by
  induction cap with
  | zero => simp [addUp]
  | succ n ih => rw [addUp,Nat.mul_succ]; exact Nat.add_le_add ih (b _)

def paths (h cap n l r : ℕ) := quick h cap (fun _ => 1) n l r

theorem pathCap (h cap n l r : ℕ) : paths h cap n l r ≤ cap^n := by
  unfold paths
  induction n generalizing l r with
  | zero => simp [quick]
  | succ n ih =>
    rw [quick,pow_succ]
    split
    · apply addCap
      intro i
      dsimp only
      split
      · rw [nowEq]; exact ih _ _
      · exact Nat.zero_le _
    exact Nat.zero_le _

theorem sumRange (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = addUp f n := by
  induction n with
  | zero => simp [addUp]
  | succ n ih => simp [List.range_succ,addUp,ih]

theorem extract (h cap n l r : ℕ) :
    quick h cap (combined h) n l r = paths h cap n l r + 2^64 * scan h cap n l r := by
  unfold paths
  induction n generalizing l r with
  | zero => simp only [quick,scan,combined]; split <;> norm_num
  | succ n ih =>
    rw [quick,quick,scan]
    split
    · rw [sumRange]
      apply additive
      intro i
      dsimp only
      split
      next p =>
        have z := Nat.ble_eq.mp p
        rw [if_pos z,nowEq,nowEq,nowEq,ih]
      next p =>
        split
        next z => have q := Nat.ble_eq_true_of_le z; grind
        next => simp
    · simp

theorem unpack (h a b : ℕ) (ht : h ≤ 11) (run : quick h h (combined h) 12 0 0 = a * 2^64 + b)
    (small : b < 2^64) : paths h h 12 0 0 = b ∧ scan h h 12 0 0 = a := by
  rw [extract] at run
  have upper := (pathCap h h 12 0 0).trans (Nat.pow_le_pow_left ht 12)
  omega

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge

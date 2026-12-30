import ShrinkTrim2752

/-! Shrink2752.md, separate natural coordinates for endpoint sums. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct
set_option autoImplicit false
set_option maxHeartbeats 1800000

def acc (h : Nat) (x : Nat → Nat) (m : Nat) :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun i a => Nat.add (Nat.mul 32400 a) (Nat.mul (h.choose i) (x i))) m

theorem acc_eq (h : Nat) (x : Nat → Nat) (N m : Nat) (hm : m ≤ N+1) :
    natSum m (fun i => Nat.mul (Nat.mul (h.choose i) (32400^(N-i))) (x i)) =
      Nat.mul (32400^(N+1-m)) (acc h x m) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change natSum k (fun i => Nat.mul (Nat.mul (h.choose i) (32400^(N-i))) (x i)) +
      h.choose k * 32400^(N-k) * x k =
      32400^(N+1-(k+1)) * (32400 * acc h x k + h.choose k * x k)
    rw [ih (by omega), show N+1-k = N-k+1 by omega,
      show N+1-(k+1) = N-k by omega, pow_succ, Nat.mul_eq]
    ring

def separate (s n w : Nat) (K : Nat → Nat → Nat) (Q : Nat → Data) (c h : Nat) :=
  let pair := fun f => key c fun i => key f fun k => key (h-k) fun b => terms n w K Q i k b
  let m := h+1-s
  let q := 32400^(n-c+1-m)
  (Nat.mul q (acc h (fun i => (pair i).1) m) : ℤ) -
    (Nat.mul q (acc h (fun i => (pair i).2) m) : ℤ)

theorem separate_eq (s n w : Nat) (K : Nat → Nat → Nat) (Q : Nat → Data)
    (c h : Nat) (hc : c+h ≤ n) :
    separate s n w K Q c h = Adaptive.prune s n w K Q c h := by
  have hm : h+1-s ≤ n-c+1 := by omega
  unfold separate Adaptive.prune
  dsimp only
  rw [← acc_eq h _ (n-c) (h+1-s) hm, ← acc_eq h _ (n-c) (h+1-s) hm]

theorem separate_value {n w A : Nat} {T : Moments} {z : Job} {s : Nat}
    (p : pass n w A T z s = true) (c h : Nat) (hc : c+h ≤ n) :
    separate s n w (compressed w z.1) (columns A (shelf n w T) z) c h =
      value n w A (shelf n w T) c h z := by
  rw [separate_eq _ _ _ _ _ _ _ hc]
  exact single_eq p c h

#print axioms acc_eq
#print axioms separate_eq
#print axioms separate_value
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct

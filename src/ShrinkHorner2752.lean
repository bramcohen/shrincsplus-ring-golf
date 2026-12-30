import ShrinkTrim2752

/-! Shrink2752.md, one final radix power per pruned sum. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct
set_option autoImplicit false
set_option maxHeartbeats 1800000

def horner (B : ℤ) (g : Nat → ℤ) (m : Nat) :=
  Nat.rec (motive := fun _ => ℤ) 0 (fun i acc => B * acc + g i) m

theorem horner_eq (B : ℤ) (g : Nat → ℤ) (N m : Nat) (hm : m ≤ N+1) :
    scan m (fun i => B^(N-i) * g i) = B^(N+1-m) * horner B g m := by
  induction m with
  | zero =>
    change (0 : ℤ) = B^(N+1-0) * 0
    rw [mul_zero]
  | succ k ih =>
    change scan k (fun i => B^(N-i) * g i) + B^(N-k) * g k =
      B^(N+1-(k+1)) * (B * horner B g k + g k)
    rw [ih (by omega), show N+1-k = N-k+1 by omega,
      show N+1-(k+1) = N-k by omega, pow_succ, mul_add, mul_assoc]

def scaled (B : ℤ) (g : Nat → ℤ) (N m : Nat) : ℤ :=
  if m = 0 then 0 else B^(N+1-m) * horner B g m

theorem scaled_eq (B : ℤ) (g : Nat → ℤ) (N m : Nat) (hm : m ≤ N+1) :
    scaled B g N m = scan m (fun i => B^(N-i) * g i) := by
  unfold scaled
  split
  · subst m
    rfl
  · exact (horner_eq B g N m hm).symm

def short (s n w : Nat) (K : Nat → Nat → Nat) (Q : Nat → Data) (c h : Nat) :=
  let pair := fun f => key c fun i => key f fun k => key (h-k) fun b => terms n w K Q i k b
  scaled 32400 (fun f => (h.choose f : ℤ) * (((pair f).1 : ℤ) - ((pair f).2 : ℤ))) (n-c) (h+1-s)

theorem short_eq (s n w : Nat) (K : Nat → Nat → Nat) (Q : Nat → Data)
    (c h : Nat) (hc : c+h ≤ n) :
    short s n w K Q c h = Adaptive.prune s n w K Q c h := by
  unfold short Adaptive.prune
  dsimp only
  rw [scaled_eq _ _ (n-c) (h+1-s) (by omega), diff]
  congr 1
  funext i
  simp only [Nat.mul_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

theorem short_value {n w A : Nat} {T : Moments} {z : Job} {s : Nat}
    (p : pass n w A T z s = true) (c h : Nat) (hc : c+h ≤ n) :
    short s n w (compressed w z.1) (columns A (shelf n w T) z) c h =
      value n w A (shelf n w T) c h z := by
  rw [short_eq _ _ _ _ _ _ _ hc]
  exact single_eq p c h

#print axioms horner_eq
#print axioms scaled_eq
#print axioms short_eq
#print axioms short_value
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct

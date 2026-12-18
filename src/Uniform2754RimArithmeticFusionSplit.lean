import Uniform2754RimArithmeticFusionFast
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
set_option maxHeartbeats 800000

def natSum (m : ℕ) (g : ℕ → ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i t => Nat.add t (g i)) m

def terms (n w : ℕ) (K : ℕ → ℕ → ℕ) (Q : ℕ → Data) (c f b : ℕ) :=
  let k := K c f
  let v := Q b
  let r := Nat.shiftRight (unsigned (2^w) n v) (w*(n-(c+f)))
  let a := Nat.land (Nat.shiftRight (Nat.mul k r) (w*(c+f))) (2^w-1)
  (a, Nat.mul (Nat.mod k (2^w-1)) v.2)

def split (n w : ℕ) (K : ℕ → ℕ → ℕ) (Q : ℕ → Data) (c h : ℕ) :=
  let pair := fun f => key c fun i => key f fun k => key (h-k) fun b => terms n w K Q i k b
  let mul := fun f => Nat.mul (h.choose f) (32400^(n-c-f))
  (natSum (h+1) (fun f => Nat.mul (mul f) (pair f).1) : ℤ) -
   (natSum (h+1) (fun f => Nat.mul (mul f) (pair f).2) : ℤ)

theorem diff (m : ℕ) (a b : ℕ → ℕ) :
    (natSum m a:ℤ) - natSum m b = scan m (fun i => (a i:ℤ) - b i) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change ((natSum k a + a k:ℕ):ℤ) - ((natSum k b + b k:ℕ):ℤ) =
      scan k (fun i => (a i:ℤ) - b i) + _
    rw [←ih,Nat.cast_add,Nat.cast_add]
    ring

theorem split_eq (n w : ℕ) (K : ℕ → ℕ → ℕ) (Q : ℕ → Data) (c h : ℕ) :
    split n w K Q c h = calculate n w K Q c h := by
  unfold split calculate
  dsimp only
  rw [diff]
  congr 1
  funext i
  simp only [key_eq,terms,one,extract,Nat.mul_eq,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,mul_assoc, mul_sub]
  rfl
#print axioms split_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion

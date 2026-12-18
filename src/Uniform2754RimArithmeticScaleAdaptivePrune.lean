import Uniform2754RimArithmeticFusionSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive
open Fusion
set_option maxHeartbeats 1800000

def quiet (s : ℕ) (Q : ℕ → Data) :=
  (List.range s).all fun b => decide (Q b = (0,0))

def prune (s n w : ℕ) (K : ℕ → ℕ → ℕ) (Q : ℕ → Data) (c h : ℕ) :=
  let pair := fun f => key c fun i => key f fun k => key (h-k) fun b => terms n w K Q i k b
  let mul := fun f => Nat.mul (h.choose f) (32400^(n-c-f))
  (natSum (h+1-s) (fun f => Nat.mul (mul f) (pair f).1) : ℤ) -
   (natSum (h+1-s) (fun f => Nat.mul (mul f) (pair f).2) : ℤ)

private theorem shorten (m n : ℕ) (g : ℕ → ℕ)
    (h : m ≤ n) (e : ∀ i, m ≤ i → i < n → g i = 0) :
    natSum m g = natSum n g := by
  induction n with
  | zero => rw [show m=0 by omega]
  | succ n ih =>
    by_cases t : m=n+1
    · rw [t]
    · have a := ih (by omega) (fun i hi ki => e i hi (by omega))
      change natSum m g = Nat.add (natSum n g) (g n)
      rw [e n (by omega) (by omega),Nat.add_eq,a,Nat.add_zero]

theorem prune_eq {s : ℕ} (n w : ℕ) (K : ℕ → ℕ → ℕ) (Q : ℕ → Data)
    (hq : quiet s Q = true) (c h : ℕ) :
    prune s n w K Q c h = Fusion.split n w K Q c h := by
  have e (f : ℕ) (lo : h+1-s ≤ f) (hi : f < h+1) :
      terms n w K Q c f (h-f) = (0,0) := by
    have a : Q (h-f) = (0,0) :=
      of_decide_eq_true (List.all_eq_true.mp hq _ (List.mem_range.mpr (by omega)))
    simp [terms,a,unsigned,Nat.mul_eq,Nat.shiftRight_eq_div_pow]
  simp only [prune,Fusion.split,key_eq]
  congr 2
  all_goals
    apply shorten _ _ _ (by omega)
    intro i lo hi
    simp [e i lo hi,Nat.mul_eq]

#print axioms prune_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive

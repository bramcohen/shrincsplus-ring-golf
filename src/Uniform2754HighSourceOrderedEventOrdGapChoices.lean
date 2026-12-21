import Uniform2754HighSourceOrderedEventOrdGapInterval

/-! Expand the matrix product into an ordinary sum over all binary words.
The edge price assigns half of each site weight to each incident edge. -/
namespace Uniform2754.GapTransfer
noncomputable section

def atBit (x : Pair) (a : Bool) := if a then x.2 else x.1

def edge (T : Kernel) (a b : Bool) :=
  if a then (if b then T.marked else T.cross)
  else (if b then T.cross else T.vacant)

def total : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => total n (fun xs => f (false::xs)) + total n (fun xs => f (true::xs))

theorem total_le (n : ℕ) {f g : List Bool → ℝ} (h : ∀ xs, f xs ≤ g xs) :
    total n f ≤ total n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    rw [total,total]
    exact add_le_add (ih (fun xs => h (false::xs))) (ih (fun xs => h (true::xs)))

theorem total_mul (n : ℕ) (r : ℝ) (f : List Bool → ℝ) :
    total n (fun xs => r * f xs) = r * total n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [total,total,ih,ih,mul_add]

def tail (T : Kernel) (y : Pair) : Bool → List Bool → ℝ
  | a, [] => atBit y a
  | a, b::xs => edge T a b * tail T y b xs

def charge (T : Kernel) (x y : Pair) : List Bool → ℝ
  | [] => 0
  | a::xs => atBit x a * tail T y a xs

theorem tail_sum (T : Kernel) (y : Pair) (n : ℕ) (a : Bool) :
    total n (tail T y a) = atBit (T.walk n y) a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [total]
    simp only [tail,total_mul,ih,Kernel.walk]
    cases a <;> rfl

theorem charge_sum (T : Kernel) (x y : Pair) (n : ℕ) :
    total (n+1) (charge T x y) = dot x (T.walk n y) := by
  rw [total]
  simp only [charge,total_mul,tail_sum]
  rfl

#print axioms charge_sum
end
end Uniform2754.GapTransfer

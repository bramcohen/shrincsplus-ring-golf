import Alias29IntegerAdjusted
namespace Alias29.Integer
set_option maxRecDepth 60000
set_option exponentiation.threshold 90000
def lowMask := (B^66-1)/(B-1)*(2^240-1)
def fitsWord (x : Nat) := x &&& lowMask = x
instance (x : Nat) : Decidable (fitsWord x) := by unfold fitsWord;infer_instance
def shapeSafe (q j : Nat) (F : Nat → Nat) :=
  let n := min q 10
  ∀ z ≤ (if 3≤j then n else 0), ∀ y ≤ (if 2≤j then n-z else 0),
  ∀ x ≤ n-z-y, ∀ k ≤ n-z-y-x,
  ∀ tx ≤ (if 9≤j then min 1 x else 0), ∀ ty ≤ (if 10≤j then min 1 y else 0),
    fitsWord (F (tagKey k x y z tx ty 0))
instance (q j : Nat) (F : Nat → Nat) : Decidable (shapeSafe q j F) := by
  unfold shapeSafe;dsimp only;infer_instance
def singleSafe (q : Nat) (f : Nat → Nat) := ∀ k ≤ q, f k < 2^240
instance (q : Nat) (f : Nat → Nat) : Decidable (singleSafe q f) := by unfold singleSafe;infer_instance
abbrev SZ (u q j k : Nat) := shapeSafe q j (phase u q k) ∧ singleSafe q (uniform u q k)
theorem szOf {u q j k : Nat} {c v : Nat → Nat}
    (hc : c = phase u q k) (hv : v = uniform u q k)
    (h : shapeSafe q j c ∧ singleSafe q v := by decide +kernel) : SZ u q j k := by
  subst c v; exact h
end Alias29.Integer

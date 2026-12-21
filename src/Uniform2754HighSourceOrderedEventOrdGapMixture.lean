import Uniform2754HighSourceOrderedEventOrdGapAncestor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Paying each active half of an octet once at a binary join. -/
namespace Uniform2754.GapTransfer.Mixture
noncomputable section
open Ancestor

/-- Allow the half with probability p. A forbidden half must be idle. -/
def gate (allow used : Bool) : ℝ := if allow || !used then 1 else 0

def mix (p : ℝ) (f : Bool → ℝ) : ℝ := (1-p) * f false + p * f true

theorem gate_join (p : ℝ) (a b : Bool) :
    mix p (fun i => gate i a * gate i b) = pay (a || b) p := by
  cases a <;> cases b <;> simp [gate, mix, pay]

variable {α β : Type} [Fintype α] [Fintype β]

/-- Each half chooses a single permission bit for both subtrees.
A subtree may use both halves. Its two permission tests are multiplied. -/
def allowed (f : α → ℝ) (a b : α → Bool) (i j : Bool) : ℝ :=
  ∑ x, f x * gate i (a x) * gate j (b x)

/-- Four nonnegative combinations suffice when p and q are in [0,1].
The two subtree sums can be computed independently for each permission pair. -/
theorem combine (p q : ℝ) (f : α → ℝ) (g : β → ℝ)
    (a b : α → Bool) (c d : β → Bool) :
    mix p (fun i => mix q (fun j => allowed f a b i j * allowed g c d i j)) =
      ∑ x, ∑ y, f x * g y * pay (a x || c y) p * pay (b x || d y) q := by
  simp only [allowed, mix, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [← gate_join, ← gate_join]
  unfold mix
  ring

theorem mono {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) {f g : Bool → ℝ}
    (h : ∀ i, f i ≤ g i) : mix p f ≤ mix p g :=
  add_le_add (mul_le_mul_of_nonneg_left (h false) (sub_nonneg.mpr h1))
    (mul_le_mul_of_nonneg_left (h true) hp)

#print axioms combine
#print axioms mono
end
end Uniform2754.GapTransfer.Mixture

import Uniform2752Trees
import Uniform2752Bridge
import Alias29PortGeo

/-! Adaptation of the 2,753 `SaltMachineNewQuote` to the 2,752 setup.  Built in isolation before landing.

* `Shape` is `Uniform2752.Trees.Shape` (`leaf n`, `join m n t a b`: modulus `m`, child width `n`,
  cap `t`); the source `join m C n` is this `join m n t` (`C` is the child width, `n` the cap).
* `layout i` of `Uniform2753Installed` is `Uniform2752.Trees.ht i`.
* `chance (i+1)` of `Uniform2753Bridge` is `Uniform2752.Bridge.chance d (i+1)`; main has no
  instance of `Uniform2752.Bridge.Data`, so `d` is a parameter of `Paid`.
* `Tape`, `row`, `left`, `right`, `same`, `reach`, `G` are copied unchanged from
  `Uniform2754ChainServiceNewStopped` (not on main); they use no 2,753 numeral. -/
namespace Uniform2752.Salt
open ShrincsGolfCandidate.Match Finset BigOperators
open scoped Classical
noncomputable section
set_option autoImplicit false

abbrev Tape (C : ℕ) (R : Type) := Fin C ⊕ Fin C → R

section tape
variable {R : Type} [Fintype R] [DecidableEq R] [Nonempty R] {C : ℕ}

def row (h : Tape C R) (side : Fin C → Fin C ⊕ Fin C) (i : ℕ) : R :=
  if hi : i < C then h (side ⟨i,hi⟩) else Classical.arbitrary R

def left (h : Tape C R) := (List.range C).map (row h Sum.inl)
def right (h : Tape C R) := (List.range C).map (row h Sum.inr)
def same (x y : R) := decide (x = y)
def reach (h : Tape C R) (T : ℕ) := tauH same (left h) (right h) T
end tape

def G (z : ℝ) (A B : ℕ → ℝ) (s : ℕ) := z ^ s * (A ((s+1)/2) * B (s/2))

/-- Uniform label cost before any rounded or distributional correction. -/
def step (z : ℝ) (m C : ℕ) (A B : ℕ → ℝ) (T : ℕ) : ℝ :=
  match m with
  | 0 => 0
  | b+1 => 𝔼 h : Tape C (Fin (b+1)), G z A B (reach h T)

/-- The parent's stopped step has paid the first call of each tip. -/
inductive Levels (z : ℝ) (wt : ℕ) : Uniform2752.Trees.Shape → (ℕ → ℝ) → Prop where
  | tip {n : ℕ} {P : ℕ → ℝ}
      (cost : ∀ T ≤ n, z^((wt-1)*T) ≤ P T) :
      Levels z wt (Uniform2752.Trees.Shape.leaf n) P
  | join {m C n : ℕ} {a b : Uniform2752.Trees.Shape} {A B P : ℕ → ℝ}
      (left : Levels z wt a A) (right : Levels z wt b B)
      (cost : ∀ T ≤ n, step z m C A B T ≤ P T) :
      Levels z wt (Uniform2752.Trees.Shape.join m C n a b) P

inductive Last (z : ℝ) (wt : ℕ) (p : ℝ) (price : ℝ) : Uniform2752.Trees.Shape → Prop where
  | root {m C n : ℕ} {a b : Uniform2752.Trees.Shape} {A B : ℕ → ℝ}
      (left : Levels z wt a A) (right : Levels z wt b B)
      (cost : geo p n (fun T => z^T * step z m C A B T) ≤ price) :
      Last z wt p price (Uniform2752.Trees.Shape.join m C n a b)

def weight (i : Fin 3) : ℕ := if i.val = 0 then 1 else 2

/-- `d` is the 2,752 layer data (`Uniform2752.Bridge.Data`), not instantiated on main. -/
def Paid (d : Uniform2752.Bridge.Data) (z : ℝ) (i : Fin 3) (price : ℝ) : Prop :=
  Last z (weight i) ((Uniform2752.Bridge.chance d (i.val+1) : ℚ) : ℝ) price
    (Uniform2752.Trees.ht i)

end
end Uniform2752.Salt

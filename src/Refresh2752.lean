import HonestRetryTape
namespace Uniform2752.Refresh
open scoped Classical BigOperators NNRat
noncomputable section
set_option autoImplicit false
variable {I A E : Type} {N : ℕ}
abbrev Sample (I A : Type) (N : ℕ) := (I → A) × (Fin N → A)
abbrev Draw (I A : Type) := A × (I → A)
def paint (keep : Set I) (x u : I → A) : I → A :=
 fun i => if i ∈ keep then x i else u i
variable [NeZero N]
def pos (N : ℕ) [NeZero N] (n : ℕ) : Fin N :=
 ⟨N - (n+1), by have := NeZero.pos N; omega⟩
def refresh (keep : A → Set I) (n : ℕ) (x : Sample I A N) (o : Draw I A) :
    Sample I A N :=
 (paint (keep o.1) x.1 o.2, Function.update x.2 (pos N n) o.1)
variable [AddCommMonoid E] [Module ℚ≥0 E]
variable [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
end
end Uniform2752.Refresh

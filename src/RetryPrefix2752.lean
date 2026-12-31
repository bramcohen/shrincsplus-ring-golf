import RetryBudget
import HonestRetryBound
namespace Uniform2752.RetryPrefix
open Alias29.SignRetry Finset
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
abbrev Step (S X : Type) := ℕ → ℕ → S → X → Decision S
structure Access (S X : Type) where
 ready : ℕ → ℕ → S → X → Prop
 free : ℕ → ℕ → S → X → X → Prop
variable {S X : Type}
inductive Next (k : ℕ) : Decision S → ℕ → S → Prop
 | skip (g : S) : Next k (.skip g) (k+1) g
 | retry (g : S) : Next k (.retry g) k g
namespace Access
variable (a : Access S X) (step : Step S X) (fuel slots : ℕ)
variable {a step fuel slots}
variable [Fintype X]
variable {s r : ℚ}
omit [Fintype X] in
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]
end Access
end
end Uniform2752.RetryPrefix

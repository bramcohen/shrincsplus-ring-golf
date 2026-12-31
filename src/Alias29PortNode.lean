import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Alias29PortProb
open Finset BigOperators
namespace ShrincsGolfCandidate.Match
section
variable {R : Type*} [Fintype R] [DecidableEq R]
end
def Uniq {V γ : Type*} (U : Finset γ) (h : γ → V) (x : γ) : Prop := ∀ y ∈ U, y ≠ x → h y ≠ h x
instance {V γ : Type*} [DecidableEq V] [DecidableEq γ] (U : Finset γ) (h : γ → V) :
 DecidablePred (Uniq U h) := fun x => inferInstanceAs (Decidable (∀ y ∈ U, y ≠ x → h y ≠ h x))
section node
variable {V R γ : Type*} [Fintype V] [Fintype R] [Fintype γ] [DecidableEq R] [DecidableEq V]
 [DecidableEq γ]
def cntS (res : V → R) (I J : Finset γ) (h : γ → V) : ℕ := #{p ∈ I ×ˢ J | res (h p.1) = res (h p.2)}
end node
end ShrincsGolfCandidate.Match

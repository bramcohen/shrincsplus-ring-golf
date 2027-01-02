import HeavyWordLane2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Words
open Read

open Polynomial

abbrev Draw (R : Type) := Fin 5 × R × Word
variable {R : Type} [Fintype R] (below : R → R → Fin 4 → Bool)

def choices (R : Type) [Fintype R] (S : Finset (Fin 5)) : Finset (Draw R) :=
  S ×ˢ univ ×ˢ univ

def whenExit (b : Word) (x : Draw R) := exitAt x.1 b x.2.2

def mask (z : R) (b : Word) (x : Draw R) :=
  missed below z x.2.1 x.1 (whenExit b x)

def atom (z : R) (b : Word) (I : Mask) (x : Draw R) : Polynomial ℕ :=
  if I ⊆ mask below z b x then X ^ live (whenExit b x) else 0

def lane (z : R) (I : Mask) (S : Finset (Fin 5)) :=
  ∑ a ∈ S, ∑ d : Fin 5, term below z a d I

theorem lane_eq (z : R) (b : Word) (I : Mask) (S : Finset (Fin 5)) :
    lane below z I S = ∑ x ∈ choices R S, atom below z b I x := by
  rw [choices,sum_product,lane]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_product]
  symm
  let g := fun y d => if I ⊆ missed below z y a d then (X : Polynomial ℕ)^live d else 0
  change (∑ y : R, ∑ w : Word, g y (exitAt a b w)) = _
  have e (y : R) := exit_sum a b (g y)
  simp_rw [e]
  rw [sum_comm]
  exact sum_congr rfl fun d _ => one_exit below z a d I

variable {L : Type} [Fintype L] (S : L → Finset (Fin 5))

def draws (R : Type) [Fintype R] (S : L → Finset (Fin 5)) :=
  Fintype.piFinset (fun i => choices R (S i))

def block (z : R) (I : Mask) := ∏ i, lane below z I (S i)

theorem block_eq (z : R) (b : Word) (I : Mask) :
    block below S z I =
      ∑ x ∈ draws R S, ∏ i, atom below z b I (x i) := by
  simp only [block,fun s => lane_eq below z b I s,prod_univ_sum,draws]

#print axioms lane_eq
#print axioms block_eq
end Words
end
end Uniform2752.Heavy.Middle

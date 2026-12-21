import Uniform2754OrderedKeptRoles
import Uniform2754OrderedAssignFee
namespace Uniform2754.OrderedAssign.Placement
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {m : ℕ}

/-- 0 leaves the role unused. 1, 2 and 3 assign it to lanes B, C and D. -/
abbrev Plan (m : ℕ) := Fin m → Fin 4

def count (a : Plan m) (l : Fin 4) := ∑ i, if a i = l then 1 else (0:ℕ)

theorem card (a : Plan m) (l : Fin 4) (b : ℕ) :
    Fintype.card ({i // a i=l} ↪ Fin b) = b.descFactorial (count a l) := by
  rw [Fintype.card_embedding_eq,Fintype.card_fin]
  congr 1
  rw [count,←sum_filter,sum_const,nsmul_eq_mul,mul_one,Fintype.card_subtype,Nat.cast_id]

abbrev Choices (a : Plan m) (B C D n : ℕ) :=
  ({i // a i=1} ↪ Fin B) × ({i // a i=2} ↪ Fin C) × ({i // a i=3} ↪ Fin D) ×
    (Fin (D-count a 3) ↪ Fin n)

theorem charge (a : Plan m) (P : ℚ) (B C D n : ℕ) :
    (∑ _ : Choices a B C D n, P / 2048^(D-count a 3)) =
      assignFee P B C D (count a 1) (count a 2) (count a 3) n := by
  rw [sum_const,nsmul_eq_mul,card_univ]
  unfold Choices
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,card,card,card,
    Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,assignFee]
  push_cast
  ring

theorem count_cons (a : Plan m) (l c : Fin 4) :
    count (m:=m+1) (Fin.cons c a) l = (if c=l then 1 else 0) + count a l := by
  rw [count,Fin.sum_univ_succ]
  simp [count]
#print axioms charge
end
end Uniform2754.OrderedAssign.Placement

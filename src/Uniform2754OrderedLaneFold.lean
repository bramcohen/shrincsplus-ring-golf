import Uniform2754OrderedLanePlacement
import Uniform2754OrderedAssignFee
namespace Uniform2754.OrderedAssign.Placement
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {m : ℕ}

abbrev Pay := ℕ → ℕ → ℕ → ℚ
abbrev Weight := Fin 4 → ℚ

def step (w : Weight) (P : Pay) : Pay :=
  fun i j h => w 0 * P i j h + w 1 * P (i+1) j h +
    w 2 * P i (j+1) h + w 3 * P i j (h+1)

def roll : (m : ℕ) → (Fin m → Weight) → Pay → Pay
  | 0, _, P => P
  | n+1, W, P => step (W 0) (roll n (fun i => W i.succ) P)

def eval (W : Fin m → Weight) (P : Pay) : Pay := fun i j h =>
  ∑ a : Plan m, (∏ r, W r (a r)) *
    P (i+count a 1) (j+count a 2) (h+count a 3)

theorem exact_roll (W : Fin m → Weight) (P : Pay) : roll m W P = eval W P := by
  induction m with
  | zero =>
    funext i j h
    simp [roll,eval,Plan,count]
  | succ m ih =>
    funext i j h
    rw [roll,ih]
    unfold step eval
    dsimp only
    conv_rhs =>
      rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Fin 4)),Fintype.sum_prod_type]
    have eq (r : Fin 4) (a : Plan m) (l : Fin 4) :
        count ((Fin.consEquiv (fun _ : Fin (m+1) => Fin 4)) (r,a)) l =
          (if r=l then 1 else 0) + count a l := count_cons a l r
    simp only [eq,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    rw [Fin.sum_univ_four]
    simp only [show (0:Fin 4) ≠ 1 by decide,show (0:Fin 4) ≠ 2 by decide,
      show (0:Fin 4) ≠ 3 by decide,show (1:Fin 4) ≠ 2 by decide,show (1:Fin 4) ≠ 3 by decide,
      show (2:Fin 4) ≠ 1 by decide,show (2:Fin 4) ≠ 3 by decide,show (3:Fin 4) ≠ 1 by decide,
      show (3:Fin 4) ≠ 2 by decide,↓reduceIte,zero_add,←Nat.add_assoc,mul_sum,mul_assoc]
#print axioms exact_roll
end
end Uniform2754.OrderedAssign.Placement

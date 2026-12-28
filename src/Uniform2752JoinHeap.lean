import Uniform2752Trees
import Uniform2752TopScan

/-! One-based heap coordinates for the join address map. Check the three
lower layouts against their actual shapes, including HT1's shallow tips. -/

namespace Uniform2752.JoinHeap
set_option autoImplicit false
set_option maxHeartbeats 1600000

def leaves (t : Fin 4) : ℕ :=
  if t = 1 then 992 else if t = 3 then 412 else 512

def depth (t : Fin 4) : ℕ := if t = 1 then 10 else 9

theorem sizes (t : Fin 4) :
    leaves t ≤ 2 ^ depth t ∧ 2 ^ depth t ≤ 2 * leaves t ∧
    leaves t ≤ 992 ∧ 4 ≤ leaves t ∧ leaves t % 2 = 0 ∧ depth t ≤ 10 := by
  revert t
  decide +kernel

/-- One consumer at heap position 1 and all others at 2 through N−1. -/
theorem rest (t : Fin 4) : Fintype.card (Fin (leaves t - 2)) ≤ 990 := by
  rw [Fintype.card_fin]
  have := sizes t
  omega

def leaf (t : Fin 4) (j : ℕ) :=
  if 2 ^ depth t ≤ j then j - 2 ^ depth t else j + leaves t - 2 ^ depth t

def index (j : ℕ) := j - 2 ^ Nat.log2 j
def level (t : Fin 4) (j : ℕ) := depth t - 1 - Nat.log2 j

theorem leaf_lt {t : Fin 4} {j : ℕ} (_lo : leaves t ≤ j) (hi : j < 2*leaves t) :
    leaf t j < 1024 := by
  have := sizes t
  unfold leaf
  split <;> omega

theorem leaf_inj {t : Fin 4} {j k : ℕ} (lj : leaves t ≤ j) (hj : j < 2*leaves t)
    (lk : leaves t ≤ k) (hk : k < 2*leaves t) (e : leaf t j = leaf t k) : j = k := by
  have := sizes t
  unfold leaf at e
  split at e <;> split at e <;> omega

theorem inner {t : Fin 4} {j : ℕ} (lo : 1 ≤ j) (hi : j < leaves t) :
    index j < 1024 ∧ level t j < 10 ∧ Nat.log2 j < depth t := by
  have h := sizes t
  have d : Nat.log2 j < depth t := (Nat.log2_lt (by omega : j ≠ 0)).mpr (by omega)
  refine ⟨Nat.lt_of_le_of_lt (Nat.sub_le j _) (by omega), ?_, d⟩
  unfold level
  omega

theorem inner_inj {t : Fin 4} {j k : ℕ} (lj : 1 ≤ j) (hj : j < leaves t)
    (lk : 1 ≤ k) (hk : k < leaves t)
    (e : index j = index k) (d : level t j = level t k) : j = k := by
  have dj := (inner lj hj).2.2
  have dk := (inner lk hk).2.2
  unfold level at d
  have same : Nat.log2 j = Nat.log2 k := by omega
  have h := Nat.log2_self_le (by omega : j ≠ 0)
  have g := Nat.log2_self_le (by omega : k ≠ 0)
  unfold index at e
  rw [same] at e h
  omega

theorem siblings (t : Fin 4) (j : ℕ) : 2*j < leaves t ↔ 2*j+1 < leaves t := by
  have := sizes t
  omega

/-- At a consumer the two passes together need four times its child cap.
Every tip supplies at most eight nonces. -/
def fits (t : Fin 4) (j : ℕ) : Trees.Shape → Bool
  | .leaf n => decide (leaves t ≤ j ∧ j < 2 * leaves t ∧ n ≤ 8)
  | .join _ n _ a b =>
      decide (j < leaves t ∧ 4*n ≤ if j = 1 then 43952 else 10988) &&
      fits t (2*j) a && fits t (2*j+1) b

theorem lower : ∀ i : Fin 3, fits i.castSucc 1 (Trees.ht i) = true := by
  decide +kernel

theorem top (j : ℕ) (lo : 1 ≤ j) (hi : j < 412) :
    4 * (Top.row j).child ≤ if j = 1 then 43952 else 10988 := by
  unfold Top.row
  split_ifs <;> simp
  all_goals omega

#print axioms leaf_inj
#print axioms inner_inj
#print axioms lower
#print axioms top
end Uniform2752.JoinHeap

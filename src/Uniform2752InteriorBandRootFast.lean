import Uniform2752InteriorBandPrice

/-! Checked integer root predictors and maximum thresholds.
See InteriorSlotCost2752.md. -/
namespace Uniform2752InteriorBandPrice
open Uniform2752InteriorBandValue
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

private theorem upper {n k b : Nat} (good : n ≤ b^k)
    (f l h : Nat) (w : h ≤ l + 2^f) (br : h ≤ b ∨ l < b) :
    rootAux n k f l h ≤ b := by
  induction f generalizing l h with
  | zero =>
    rw [rootAux]
    simp only [Nat.pow_zero] at w
    omega
  | succ f ih =>
    rw [Nat.pow_succ] at w
    rw [rootAux]
    split
    · dsimp only
      split
      · exact ih _ _ (by omega) (by omega)
      · rename_i e
        have sm : (l+h)/2 < b := by
          apply Nat.lt_of_not_ge
          intro hb
          exact e (Nat.le_trans good (Nat.pow_le_pow_left hb k))
        exact ih _ _ (by omega) (.inr sm)
    · omega

private theorem lower {n k y : Nat} (good : y = 1 ∨ (y-1)^k < n)
    (f l h : Nat) (br : y ≤ h) : y ≤ rootAux n k f l h := by
  induction f generalizing l h with
  | zero => exact br
  | succ f ih =>
    rw [rootAux]
    split
    · dsimp only
      split
      · rename_i e
        refine ih _ _ ?_
        rcases good with eq | lt
        · omega
        apply Nat.le_of_not_gt
        intro small
        have le : (l+h)/2 ≤ y-1 := by omega
        exact Nat.not_lt_of_ge (Nat.le_trans e (Nat.pow_le_pow_left le k)) lt
      · exact ih _ _ br
    · exact br

theorem root_le {n k b : Nat} (pos : 0 < b) (ok : n ≤ b^k) : root n k ≤ b := by
  unfold root
  dsimp only
  exact upper ok _ _ _ (by rw [Nat.pow_succ]; omega) (.inr pos)

theorem root_candidate {n k y : Nat} (pos : 0 < y)
    (size : y ≤ 2^(cdiv (bitLength n) k)) (ok : n ≤ y^k)
    (prev : y = 1 ∨ (y-1)^k < n) : root n k = y := by
  apply Nat.le_antisymm (root_le pos ok)
  exact lower prev _ 0 _ size

def updateRoot (n k z : Nat) :=
  Nat.div (Nat.add (Nat.mul (Nat.sub k 1) z)
    (Nat.div n (Nat.pow z (Nat.sub k 1)))) k

def predict (n k hi : Nat) : Nat :=
  let z := updateRoot n k hi
  let z := updateRoot n k z
  let z := updateRoot n k z
  let z := updateRoot n k z
  let z := updateRoot n k z
  let z := updateRoot n k z
  let z := updateRoot n k z
  if Nat.pow z k < n then Nat.add z 1 else z

def rootF (n k : Nat) : Nat :=
  let hi := 2^(cdiv (bitLength n) k)
  let y := if k = 1 then n else predict n k hi
  if 0 < y ∧ y ≤ hi ∧ n ≤ y^k ∧ (y = 1 ∨ (y-1)^k < n) then y else root n k

theorem root_eq (n k : Nat) : rootF n k = root n k := by
  unfold rootF
  dsimp only
  generalize (if k = 1 then n else predict n k (2^(cdiv (bitLength n) k))) = y
  split
  · rename_i h
    exact (root_candidate h.1 h.2.1 h.2.2.1 h.2.2.2).symm
  · rfl

def mx (a b : Nat) := Nat.add (Nat.sub a b) b

theorem mx_eq (a b : Nat) : mx a b = max a b := by
  change a - b + b = max a b
  omega

def raiseRoot (b n k : Nat) :=
  if 0 < b ∧ n ≤ Nat.pow b k then b else mx b (rootF n k)

theorem raiseRoot_eq (b n k : Nat) : raiseRoot b n k = max b (root n k) := by
  unfold raiseRoot
  split
  · rename_i h
    exact (Nat.max_eq_left (root_le h.1 h.2)).symm
  · rw [mx_eq,root_eq]

#print axioms root_eq
#print axioms raiseRoot_eq
end Uniform2752InteriorBandPrice

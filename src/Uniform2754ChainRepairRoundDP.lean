import Uniform2754ChainRepairRoundRegular

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded
open _root_.Alias29
noncomputable section

abbrev Coeff := Fin 4 → Nat → Nat → Nat → Nat

def fastCoef (s : Nat) (g : Goals) : Coeff := fun d a t i =>
  bindN (quota s g d a) fun v => slot s d v t i

/-- Remaining counts index the recursive subproblems. The original recurrence
tracks the accumulated counts instead. -/
def dp (C : Coeff) : List (Fin 4) → Profile :=
  List.rec (motive := fun _ => Profile)
    (fun _ b r => if b=0 ∧ r=0 then 1 else 0)
    (fun d ds prev a b r =>
      if 2*(ds.length+1)<b then 0 else
      addN (fun t =>
        if t ≤ b then addN (fun i =>
          if i ≤ r then
            Nat.mul (C d a t i) (bindN (Nat.add a t) fun aa =>
              bindN (Nat.sub b t) fun bb => bindN (Nat.sub r i) (prev aa bb))
          else 0) (Nat.add t 1)
        else 0) 3)

def weight (C : Coeff) (a m j l : Nat) :=
  Nat.mul (dp C (slots m) a j l) (scale^(4-(slots m).length))

end

theorem accEq {f g : Nat → Nat} (n : Nat) (h : ∀ i, i<n → f i = g i) :
    FastRows.acc f n = FastRows.acc g n := by
  exact Nat.le_antisymm (accLe n fun i e => Nat.le_of_eq (h i e))
    (accLe n fun i e => Nat.le_of_eq (h i e).symm)

theorem dpEq (s : Nat) (g : Goals) (b r : Nat) (ds : List (Fin 4)) (a j l : Nat) :
    descendInt s g b r ds a j l =
      if j ≤ b ∧ l ≤ r then dp (fastCoef s g) ds a (b-j) (r-l) else 0 := by
  induction ds generalizing a j l with
  | nil =>
    rw [descendInt]
    change (if j=b ∧ l=r then 1 else 0) =
      if j ≤ b ∧ l ≤ r then (if b-j=0 ∧ r-l=0 then 1 else 0) else 0
    split <;> split <;> (try split) <;> omega
  | cons d ds ih =>
    rw [descendInt]
    by_cases e : j ≤ b ∧ l ≤ r
    · rw [if_pos e]
      conv => rhs; unfold dp; dsimp only [List.rec]
      split
      · rw [if_pos (by omega)]
      rw [if_neg (by omega), addNEq]
      apply accEq
      intro t _
      by_cases u : t ≤ b-j
      · rw [if_pos u, addNEq]
        apply accEq
        intro i _
        rw [ih]
        by_cases v : i ≤ r-l
        · rw [if_pos v, if_pos (by omega)]
          simp only [bindNEq, fastCoef, coef]
          rw [show b-(j+t)=b-j-t by omega, show r-(l+i)=r-l-i by omega]
          rfl
        · rw [if_neg v, if_neg (by omega), Nat.mul_zero]
      · rw [if_neg u]
        have z : ∀ n, FastRows.acc (fun _ => 0) n = 0 := by
          intro n
          induction n with
          | zero => rfl
          | succ n h => rw [FastRows.acc, h]
        refine Eq.trans ?_ (z (t+1))
        apply accEq
        intro i _
        rw [ih, if_neg (by omega), Nat.mul_zero]
    · rw [if_neg e, if_pos (by omega)]

theorem weightEq (s : Nat) (g : Goals) (a m j l : Nat) :
    weight (fastCoef s g) a m j l = factor s g a m j l := by
  unfold weight factor
  rw [dpEq, if_pos ⟨Nat.zero_le _, Nat.zero_le _⟩]
  rfl

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded

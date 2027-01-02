import HeavyWordPrice2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Words
open Read

def enter (i : Fin 4) : Fin 5 := i.succ

theorem enter_injective : Function.Injective enter := by
  intro i j e
  apply Fin.ext
  exact Nat.succ.inj (congrArg Fin.val e)

structure Inputs where
  support : Mask
  slots : Fin 8 → ℕ
  enhanced : Bool

-- The forced-count and feasibility tests follow FirstCover.Law at af03faba05.
def compulsory (f : Option (Fin 4)) : ℕ := if f.isSome then 1 else 0

abbrev Positions (c m : ℕ) (f : Option (Fin 4)) :=
  Fin c ⊕ (Fin (m-compulsory f) ⊕ Fin (compulsory f))

def starts (v : Inputs) (c m : ℕ) (f : Option (Fin 4)) :
    Positions c m f → Finset (Fin 5)
  | .inl _ => {0}
  | .inr (.inl _) => v.support.image enter
  | .inr (.inr _) => {enter (f.getD 0)}

def legal (v : Inputs) (c h m : ℕ) (f : Option (Fin 4)) :=
  compulsory f ≤ m ∧ h ≤ c+m ∧ (∀ i, f = some i → i ∈ v.support) ∧
    (v.support = ∅ → m = 0)

theorem positions_card (c m : ℕ) (f : Option (Fin 4)) (h : compulsory f ≤ m) :
    Fintype.card (Positions c m f) = c+m := by
  simp only [Positions,Fintype.card_sum,Fintype.card_fin,Nat.sub_add_cancel h]

def pay (v : Inputs) (z : Fin 11) (flag : Fin 8) (c h m : ℕ) (f : Option (Fin 4)) (M : Mask) :=
  if legal v c h m f then
    ((v.slots flag - c).descFactorial (m-compulsory f) : ℚ) *
      wordPrice z (starts v c m f) (m-compulsory f) v.enhanced h M
  else 0

theorem pay_nn (v : Inputs) (z : Fin 11) (flag : Fin 8) (c h m : ℕ) (f : Option (Fin 4)) (M : Mask) :
    0 ≤ pay v z flag c h m f M := by
  rw [pay]
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (word_nn _ _ _ _ _ _)
  exact le_rfl

theorem force_zero (v : Inputs) (z : Fin 11) (flag : Fin 8) (c h : ℕ) (i : Fin 4) (M : Mask) :
    pay v z flag c h 0 (some i) M = 0 := by
  simp [pay,legal,compulsory]

theorem pay_bound (v : Inputs) (z : Fin 11) (flag : Fin 8) (c h m : ℕ) (f : Option (Fin 4))
    (M : Mask) (b : Word) (ok : legal v c h m f) :
    ((v.slots flag - c).descFactorial (m-compulsory f) : ℚ) *
      ((physicalWords (strict z) (starts v c m f) b h M : ℚ) /
        denominator z (c+m) (m-compulsory f)) ≤ pay v z flag c h m f M := by
  have w := word_bound z (starts v c m f) (m-compulsory f) v.enhanced b h M
  rw [positions_card c m f ok.1] at w
  rw [pay,if_pos ok]
  exact mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _)

#print axioms enter_injective
#print axioms positions_card
#print axioms pay_nn
#print axioms force_zero
#print axioms pay_bound
end Words
end
end Uniform2752.Heavy.Middle

import Uniform2752LargeSweepMatrix

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset
noncomputable section

/-- Transition weight classified by adjusted exits. Use exit class zero
for the last two blocks where the peak is no longer tested. -/
structure Block (X : Type) where
  mass : X → X → Fin 30 → ℚ
  nonneg : ∀ i j d, 0 ≤ mass i j d

variable {X : Type} [Fintype X]

def splitBlock (p e : ℕ) (B : Block X) : Layer X where
  common i j := ∑ d, if d.val ≤ e ∧ d.val ≤ p then B.mass i j d else 0
  extra i j := ∑ d, if d.val ≤ e ∧ ¬ d.val ≤ p then B.mass i j d else 0
  common_nonneg i j := sum_nonneg fun d _ => by split; exacts [B.nonneg i j d,le_rfl]
  extra_nonneg i j := sum_nonneg fun d _ => by split; exacts [B.nonneg i j d,le_rfl]

/-- The first bracket starts with paid = true. Subsequent brackets
must see a block above the preceding endpoint before termination. -/
def walk (p e : ℕ) (g : X → ℚ) : List (Block X) → Bool → X → ℚ
  | [], paid, i => if paid then g i else 0
  | B :: tail, paid, i => ∑ j, ∑ d : Fin 30, if d.val ≤ e then
      B.mass i j d * walk p e g tail (paid || decide (p < d.val)) j else 0

theorem walk_eq (p e : ℕ) (g : X → ℚ) (bs : List (Block X)) (paid : Bool) (i : X) :
    walk p e g bs paid i =
      if paid then value true g (bs.map (splitBlock p e)) i
      else crossed g (bs.map (splitBlock p e)) i := by
  induction bs generalizing paid i with
  | nil => simp [walk,value,crossed]
  | cons B bs ih =>
    cases paid <;>
      simp only [walk,List.map_cons,Bool.false_eq_true,if_false,if_true,crossed,value,act,
        matrix,splitBlock,← sum_add_distrib,add_mul,sum_mul,ih] <;>
      refine sum_congr rfl fun j _ => ?_
    all_goals
      refine sum_congr rfl fun d _ => ?_
      by_cases he : d.val ≤ e <;> by_cases hp : d.val ≤ p <;>
        simp [he,hp,show p < d.val ↔ ¬d.val ≤ p from lt_iff_not_ge]

theorem walk_le (v g : X → ℚ) (p e : ℕ) (bs : List (Block X)) (first : Bool)
    (hv : ∀ i, 0 ≤ v i) :
    ∑ i, v i * walk p e g bs first i ≤ quote v g (bs.map (splitBlock p e)) first := by
  simp only [walk_eq]
  exact term_le v g _ first hv

#print axioms walk_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix

import Uniform2754HighSourceOrderedEventOrdGapHalf
import Mathlib.Tactic.LinearCombination

/-! A price certificate for ordinary intervals. Hidden prices H₀, H₁
and H₂ allow zero, one or two blocked sides. -/
namespace Uniform2754.GapTransfer.Half
noncomputable section

def localCost (A H₀ H₁ H₂ : ℝ) (a b c : Bool) : ℝ :=
  if b then A else (1 + (if a then (if c then H₂ else H₁) else (if c then H₁ else H₀)))^2

structure Bounds (h : Half) (b F H₀ H₁ H₂ : ℝ) : Prop where
  pos : 0 < F
  run : 1 ≤ b
  nonneg : 0 ≤ h.change
  split : b*h.change^2 = 1
  none : h.vacant = 1+H₀
  both : h.blocked = 1+H₂
  order : (1+H₂)^2 ≤ (1+H₀)^2
  middle : (1+H₁)^2 ≤ (1+H₀)*(1+H₂)
  left : b*(1+H₀)^2 + h.marked^2 ≤ b*F
  right : b*h.marked^2 + (1+H₂)^2 ≤ b*F
  det : (1+H₂)^2*h.marked^2 ≤ b*((F-(1+H₀)^2)*(F-h.marked^2))

variable {h : Half} {b F H₀ H₁ H₂ : ℝ} (p : Bounds h b F H₀ H₁ H₂)

include p in
theorem prices : Prices h.table F b (h.blocked^2) := by
  refine ⟨p.pos,p.run,?_,sq_nonneg _,sq_nonneg _,?_,?_,?_,?_⟩
  · simpa only [table,p.both,p.none] using p.order
  · simp only [table]
    calc
      _ = h.blocked^2 * h.marked^2 * (b*h.change^2) := by ring
      _ = _ := by rw [p.split,mul_one]
  · simpa only [table,p.none] using p.left
  · simpa only [table,p.both] using p.right
  simpa only [table,p.both,p.none] using p.det

theorem norm_endpoint (a : Bool) (hs : b*h.change^2 = 1) :
    b * sq (h.boundary a) = endpoint h.table b (h.blocked^2) a := by
  cases a <;> simp only [sq,dot,boundary,endpoint,table,Bool.false_eq_true,if_false,if_true]
  · linear_combination h.marked^2 * hs
  linear_combination h.blocked^2 * hs

include p in
theorem walk_le (l r : Bool) (xs : List Bool) :
    h.walk (localCost (h.marked^2) H₀ H₁ H₂) r l xs ≤ h.walk h.weights r l xs := by
  have hc (a b : Bool) : 0 ≤ h.bond a b := by
    unfold bond
    split
    · exact zero_le_one
    exact p.nonneg
  let w := localCost (h.marked^2) H₀ H₁ H₂
  have hw (x y z : Bool) : 0 ≤ w x y z ∧ w x y z ≤ h.weights x y z := by
    constructor
    · unfold w localCost
      split <;> exact sq_nonneg _
    cases x <;> cases y <;> cases z <;>
      simp [w,localCost,weights,site,p.none,p.both,← pow_two,mul_comm,p.middle]
  suffices ∀ a, 0 ≤ h.walk w r a xs ∧ h.walk w r a xs ≤ h.walk h.weights r a xs from
    (this l).2
  induction xs with
  | nil => intro a; exact ⟨hc a r,le_rfl⟩
  | cons x xs ih =>
    intro a
    rw [walk,walk]
    have he := hw a x (xs.headD r)
    have hm := mul_nonneg (hc a x) he.1
    exact ⟨mul_nonneg hm (ih x).1,mul_le_mul (mul_le_mul_of_nonneg_left he.2 (hc a x))
      (ih x).2 (ih x).1 (hm.trans (mul_le_mul_of_nonneg_left he.2 (hc a x)))⟩

include p in
theorem ordinary_bound (n : ℕ) (l r : Bool) :
    total (n+1) (h.walk (localCost (h.marked^2) H₀ H₁ H₂) r l) ≤ F^(n+1) := by
  apply (total_le _ (walk_le p l r)).trans
  rw [sum_eq]
  exact priced_interval (prices p) n l r _ _ (norm_endpoint l p.split) (norm_endpoint r p.split)

#print axioms ordinary_bound
end
end Uniform2754.GapTransfer.Half

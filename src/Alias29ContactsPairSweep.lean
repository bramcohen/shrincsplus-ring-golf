import Alias29ContactsPairFinal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset Paths PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8500

variable {H : Type} [Fintype H] [DecidableEq H]

def price (w : Path) : ℕ → Bool → Bool → (H → Path) → ℚ
  | 0 => finish w
  | n+1 => fun incoming seen a =>
      ∑ d : Mask, avg (realWord w (11-(n+1)) (needMask incoming d) d
        (price w n (pending d) (paid seen d)) a)

theorem pricePos (w : Path) (n : ℕ) (incoming seen : Bool) (a : H → Path) :
    0 ≤ price w n incoming seen a := by
  induction n generalizing incoming seen with
  | zero => exact finishPos ..
  | succ n ih =>
    rw [price]
    apply sum_nonneg
    intro d _
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro z _
    rw [realWord]
    split
    · exact mul_nonneg (nonnegAvg _) (ih _ _)
    exact le_rfl

abbrev Quotes (H : Type) := ℕ → Bool → Bool → (H → Status) → ℚ

def advanceFee (u b : ℕ) (f : Fin 4 → Bool) (mark : Marks H)
    (Q : Quotes H) (incoming seen : Bool) (g : H → Status) :=
  ∑ d : Mask, jointSum g u b f (needMask incoming d) mark
    (quoteWord b d (Q (b+1) (pending d) (paid seen d)) g mark) /
      (radix b:ℚ)^Fintype.card H

structure QuoteBound (u : ℕ) (w : Path) (mark : Marks H) (Q : Quotes H) : Prop where
  tags : safe mark
  pos : ∀ b, b≤11 → ∀ incoming seen g, 0 ≤ Q b incoming seen g
  exit : ∀ incoming seen (g : H → Status) (π : H → Site → ℚ),
    (∀ j, Bounds (w.site 44) (π j) (g j).live.toNat (g j).guardRate) →
      due w g π incoming seen ≤ Q 11 incoming seen g
  step : ∀ b, b<11 → ∀ incoming seen (g : H → Status),
    advanceFee u b (flipWord w (4*b)) mark Q incoming seen g ≤ Q b incoming seen g

variable {X : Type} [DecidableEq X] {p : X → Path} {u : ℕ} {key : X → Fin u} {w : Path}
theorem sweep (hu : Width u) (hw : (w.site 0).val < u) {mark : Marks H} {Q : Quotes H}
    (q : QuoteBound u w mark Q) (n : ℕ) (hn : n≤11) (incoming seen : Bool) :
    Advances p key w (11-n) (price w n incoming seen) (Q (11-n) incoming seen) := by
  induction n generalizing incoming seen with
  | zero =>
    rw [price,Nat.sub_zero]
    exact lastStep hu hw incoming seen _ (q.exit incoming seen)
  | succ n ih =>
    let b := 11-(n+1)
    have hb : b<11 := by unfold b;omega
    have h : b+1=11-n := by unfold b;omega
    intro S M g hp old
    have nz (j) := (Nat.cast_nonneg _).trans (totalHistory hu hw (old j))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (q.step b hb incoming seen g)
      (prod_nonneg fun j _ => nz j))
    simp only [price,advanceFee]
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro d _
    have v := ih (by omega) (pending d) (paid seen d)
    rw [←h] at v
    exact oneStep hu hw hb d (needMask incoming d) mark q.tags (pricePos w n _ _)
      (q.pos _ (by omega) _ _) v S M g hp old

#print axioms sweep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired

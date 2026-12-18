import Uniform2754OutsideTripleTensor
import Uniform2754OutsideTripleSparseTerminal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
open Finset Contacts PhysicalRanks Batch Paths Returns
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000

private theorem indicatorMean {X : Type} [Fintype X] (P : X → Prop) [DecidablePred P] :
    (avg fun x => Masks.ind (P x)) =
      ((univ.filter P).card : ℚ) / Fintype.card X := by
  have eq (x : X) : Masks.ind (P x) = if P x then (1:ℚ) else 0 := by
    by_cases h : P x <;> simp [Masks.ind,h]
  unfold avg
  simp only [eq]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem conditionalCount {X : Type} [Fintype X] [Nonempty X] (P R : X → Prop)
    [DecidablePred R] (M : ℚ) (nn : 0 ≤ M)
    (upper : ∀ S : Finset X, (∀ x ∈ S, P x ∧ R x) → (S.card:ℚ) ≤ M/2048)
    (lower : (Fintype.card X:ℚ)/2050 ≤ ((univ.filter R).card:ℚ)) :
    (avg fun x => Masks.ind (P x ∧ R x)) ≤ (M/Fintype.card X * (2050/2048)) *
      (avg fun x => Masks.ind (R x)) := by
  have hv : (0:ℚ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  rw [indicatorMean,indicatorMean,←mul_div_assoc,div_le_div_iff_of_pos_right hv]
  have g := mul_le_mul_of_nonneg_left lower
    (show 0 ≤ M / Fintype.card X * (2050/2048) by positivity)
  refine (upper _ (fun _ hx => (mem_filter.mp hx).2)).trans (le_trans (le_of_eq ?_) g)
  field_simp

theorem sparsePoint (k : Fin 3) {t : ℕ} (ht : t ≤ 29) (Q : Site → Prop)
    (single : ∀ x y,Q x → Q y → x=y) (z : Terminal) :
    (avg fun x => if tag k x=z then Masks.ind (Q ((Event.path k x).site t)) else 0) ≤
      (marginal k t * (2050/2048)) * (avg fun x => if tag k x=z then (1:ℚ) else 0) := by
  have r := siteMass k (fun c => Q ((routeOf k c).site t)) z
  simp only [drawSite k _ t (by omega)] at r
  have s := siteMass k (fun _ => True) z
  simp only [show Masks.ind True = 1 by simp [Masks.ind],true_and] at s
  rw [r,s,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (colRate_nonneg k _)
  rw [←marginal_eq]
  have nn := sparseNonneg _ (ticket_site k (by omega : t≤44) ∅ (by simp))
  refine conditionalCount (fun x : Ticket => Q ((Event.path k x).site t))
    (fun x => (Event.path k x).site 44 = z.1) _ nn ?_ (terminal_lower k z.1)
  intro S h
  exact terminal_upper k ht S (fun x hx y hy => single _ _ (h x hx).1 (h y hy).1)
    z.1 (fun x hx => (h x hx).2)

#print axioms sparsePoint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor

import Uniform2754OutsideTripleSparsePoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
open Finset Contacts PhysicalRanks Batch Paths Returns
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000

theorem shortGap {d : ℕ} (hd : d ≤ 11) : Partial.siteRate d = 1/(2:ℚ)^d := by
  have a : 0 < (2:ℕ)^d := by positivity
  have b : (2:ℕ)^d ≤ 2048 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans (by decide)
  have eq : ceiling (2^d) = 1 := by unfold ceiling; omega
  rw [Partial.siteRate,eq,Nat.cast_one]

/-- Pin at t, require a return at u, and fix the guard site. The middle gap may
be arbitrarily short, including zero for compatible simultaneous requirements. -/
theorem twoCount (k : Fin 3) {t u : ℕ} (ht : t ≤ u) (hu : u ≤ 29)
    (S : Finset Ticket)
    (loc : ∀ x ∈ S, ∀ y ∈ S, (Event.path k x).site t = (Event.path k y).site t ∧
      (Event.path k x).site u = (Event.path k y).site u)
    (z : Site) (last : ∀ x ∈ S, (Event.path k x).site 44 = z) :
    (S.card : ℚ) ≤ siteBudget k t * Partial.siteRate (u-t) / 2048 := by
  have h := ticket_site k (by omega : t ≤ 44) S (fun x hx y hy => (loc x hx y hy).1)
  rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · rw [card_empty,Nat.cast_zero]
    exact div_nonneg (mul_nonneg (sparseNonneg _ h) (by unfold Partial.siteRate; positivity))
      (by norm_num)
  have r := Partial.pin h (Subset.refl S) ht (by omega : u ≤ 44)
    (fun y hy => (loc y hy x hx).1) (fun y hy => (loc y hy x hx).2)
  have f := Partial.pin r (Subset.refl S) (by omega : u ≤ 44) le_rfl
    (fun y hy => (loc y hy x hx).2) last S (Subset.refl S)
    (fun _ _ _ _ => ⟨rfl,fun i lo hi => False.elim (by omega)⟩)
  rw [Nat.sub_self,pow_zero,mul_one] at f
  refine f.trans ?_
  rw [← mul_one_div (siteBudget k t * Partial.siteRate (u-t))]
  apply mul_le_mul_of_nonneg_left _ (sparseNonneg _ r)
  rw [Partial.siteRate,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  have v := ceilingPower (show 11 ≤ 44-u by omega) le_rfl
  rw [show (2:ℕ)^11 = 2048 by decide] at v
  exact_mod_cast v

theorem twoBound (k : Fin 3) {t u : ℕ} (ht : t ≤ u) (hu : u ≤ 29)
    (Q : Site → Site → Prop)
    (single : ∀ x y a b, Q x y → Q a b → x=a ∧ y=b) (z : Terminal) :
    (avg fun x => if tag k x=z then
      Masks.ind (Q ((Event.path k x).site t) ((Event.path k x).site u)) else 0) ≤
      (marginal k t * Partial.siteRate (u-t) * (2050/2048)) *
        (avg fun x => if tag k x=z then (1:ℚ) else 0) := by
  have r := siteMass k (fun c => Q ((routeOf k c).site t) ((routeOf k c).site u)) z
  simp only [drawSite k _ t (by omega),drawSite k _ u (by omega)] at r
  have s := siteMass k (fun _ => True) z
  simp only [show Masks.ind True = 1 by simp [Masks.ind],true_and] at s
  rw [r,s,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (colRate_nonneg k _)
  rw [←marginal_eq,div_mul_eq_mul_div]
  have nn := sparseNonneg _ (ticket_site k (by omega : t≤44) ∅ (by simp))
  have nr : 0 ≤ Partial.siteRate (u-t) :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num : (0:ℚ)≤2) _)
  refine conditionalCount
    (fun x : Ticket => Q ((Event.path k x).site t) ((Event.path k x).site u))
    (fun x => (Event.path k x).site 44 = z.1) (siteBudget k t * Partial.siteRate (u-t))
    (mul_nonneg nn nr) ?_ (terminal_lower k z.1)
  intro S h
  exact twoCount k ht hu S (fun x hx y hy => single _ _ _ _ (h x hx).1 (h y hy).1)
    z.1 (fun x hx => (h x hx).2)

#print axioms twoBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor

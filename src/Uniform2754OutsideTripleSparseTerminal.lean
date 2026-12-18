import Uniform2754OutsideTripleReturnSparse

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Returns
open Finset Contacts Cover Batch Paths PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

theorem terminal_upper (k : Fin 3) {t : ℕ} (ht : t ≤ 29) (S : Finset Ticket)
    (loc : ∀ x ∈ S, ∀ y ∈ S, (Event.path k x).site t = (Event.path k y).site t)
    (z : Site) (last : ∀ x ∈ S, (Event.path k x).site 44 = z) :
    (S.card : ℚ) ≤ siteBudget k t / 2048 := by
  have h := ticket_site k (by omega : t ≤ 44) S loc
  have nn := sparseNonneg _ h
  rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · rw [card_empty,Nat.cast_zero]
    exact div_nonneg nn (by norm_num)
  have u := Partial.pin h (Subset.refl S) (by omega : t ≤ 44) le_rfl
    (fun y hy => loc y hy x hx) last S (Subset.refl S)
    (fun _ _ _ _ => ⟨rfl,fun i lo hi => False.elim (by omega)⟩)
  rw [Nat.sub_self,pow_zero,mul_one] at u
  refine u.trans ?_
  rw [← mul_one_div (siteBudget k t)]
  apply mul_le_mul_of_nonneg_left _ nn
  rw [Partial.siteRate,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  have v := ceilingPower (show 11 ≤ 44-t by omega) le_rfl
  rw [show (2:ℕ)^11 = 2048 by decide] at v
  exact_mod_cast v

theorem terminal_max (k : Fin 3) (S : Finset Ticket)
    (loc : ∀ x ∈ S, ∀ y ∈ S, (Event.path k x).site 44 = (Event.path k y).site 44) :
    (S.card : ℚ) ≤ siteBudget k 44 := by
  have u := ticket_site k le_rfl S loc S (Subset.refl S)
    (fun _ _ _ _ => ⟨rfl,fun i lo hi => False.elim (by omega)⟩)
  rwa [Nat.sub_self,pow_zero,mul_one] at u

-- The binder-name linter exceeds 12000 recursive calls normalizing the full ticket count.
set_option linter.constructorNameAsVariable false in
/-- Use the upper count from flattening owners and 44 bits on all other sites.
The rounding loss on 2048 complementary sites still fits the 1/2050 floor. -/
theorem terminal_lower (k : Fin 3) (z : Site) :
    (Fintype.card Ticket : ℚ) / 2050 ≤
      ((Finset.univ.filter (fun x : Ticket => (Event.path k x).site 44 = z)).card : ℚ) := by
  let f := fun x : Ticket => (Event.path k x).site 44
  have other := groupCount f (univ.filter (fun x => ¬ f x = z)) (univ.erase z)
    (fun x hx => mem_erase.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩)
    (siteBudget k 44) 1 (fun T _ h => by rw [mul_one]; exact terminal_max k T h)
  rw [mul_one,card_erase_of_mem (mem_univ _),card_univ,show Fintype.card Site=2049 from Fintype.card_fin _,
    show 2049-1=2048 by decide] at other
  have tot := card_filter_add_card_filter_not (s:=univ) (fun x => f x = z)
  rw [card_univ] at tot
  have sum : (↑(univ.filter fun x => f x = z).card : ℚ) +
      (↑(univ.filter fun x => ¬ f x = z).card : ℚ) = Fintype.card Ticket := by
    exact_mod_cast tot
  have gap : (Fintype.card Ticket : ℚ) / 2050 + (↑(2048:ℕ):ℚ)*siteBudget k 44 ≤
      Fintype.card Ticket := by
    rw [free_count k,siteBudget]
    have nf : 0 ≤ free k := sparseNonneg _ (free_sparse k)
    fin_cases k <;> norm_num [Event.width,ceiling] at nf ⊢ <;> linarith only [nf]
  change _ ≤ (↑(univ.filter fun x => f x = z).card : ℚ)
  exact le_of_add_le_add_right ((add_le_add_right other _).trans (gap.trans_eq sum.symm))

#print axioms terminal_upper
#print axioms terminal_lower
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Returns

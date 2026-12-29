import Uniform2752InteriorBandHeads

/-! Sweep the roots on either side of a distinguished root with its
own destination prices. Its auxiliary selection constant drops out. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
  {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ} {I : Finset ρ}

omit [Fintype ρ] in
theorem hyp_with_dummy (B0 : 0 < M.B) (κ0 : ∀ t m, 0 ≤ M.κ t m)
    (δ0 : ∀ x y, 0 ≤ M.δ x y) (a0 : ∀ x, 0 ≤ M.a x)
    (Y0 : ∀ y ∈ M.Y, M.root y = none)
    (mon : ∀ t, ∀ m ∈ M.Mon t, ∀ x ∈ m, M.root x = some t)
    (P0 : ∀ y, 0 ≤ P y) (dummy : ∀ x ∈ M.sitesOf v, M.a x = 1)
    (sel : ∀ t, t ≠ v → ∀ J ⊆ M.sitesOf t,
      ∑ m ∈ (M.Mon t).filter (fun m => J ⊆ m), M.κ t m * ∏ s ∈ m, P s / M.B ≤
        H t * ∏ x ∈ J, M.a x) :
    M.Hyp (Function.update H v (∑ m ∈ M.Mon v, M.κ v m * ∏ s ∈ m, P s / M.B)) P := by
  refine ⟨B0,κ0,δ0,a0,Y0,mon,?_⟩
  intro t J hJ
  by_cases e : t = v
  · subst t
    rw [Function.update_self,prod_eq_one (fun x hx => dummy x (hJ hx)),mul_one]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ =>
      mul_nonneg (κ0 _ m) (prod_nonneg fun s _ => div_nonneg (P0 s) B0.le)
  rw [Function.update_of_ne e]
  exact sel t e J hJ

theorem staged (h : M.Hyp H P) (L R : Finset ρ)
    (left : ∀ x ∈ L, x < v) (right : ∀ x ∈ R, v < x)
    (b direct : ι → ℚ) (fee : ℚ) (b0 : ∀ y, 0 ≤ b y)
    (d0 : ∀ y, 0 ≤ direct y) (f0 : 0 ≤ fee)
    (budget : ∀ y, b y + (∑ t ∈ L, M.Δ t y) + direct y + (∑ t ∈ R, M.Δ t y) ≤ P y)
    (charge : ∀ c, M.ok R c → M.HeadBound v (nonheads M R c)
      (univ.filter (compat M v R c)) (fun y => b y + ∑ t ∈ L, M.Δ t y) direct fee) :
    M.total (L ∪ insert v R) b ≤ (∏ t ∈ L, H t) *
      (fee * ((∏ t ∈ R, H t) * ∏ y ∈ M.Y, P y / M.B)) := by
  induction L using Finset.induction_on_min generalizing b with
  | empty =>
    simp only [sum_empty,add_zero,empty_union,prod_empty,one_mul] at *
    exact (head_step h right (fun e => lt_irrefl v (right v e)) b direct fee b0 charge).trans
      (mul_le_mul_of_nonneg_left (elim h R _ (fun y => add_nonneg (b0 y) (d0 y)) budget) f0)
  | insert x L lt ih =>
    have xv := left x (mem_insert_self _ _)
    have xl : x ∉ L := fun e => lt_irrefl x (lt x e)
    have first : ∀ t ∈ L ∪ insert v R, x < t := by
      intro t ht
      rcases mem_union.mp ht with e | e
      · exact lt t e
      rcases mem_insert.mp e with rfl | e
      · exact xv
      exact lt_trans xv (right t e)
    have bP : ∀ y, b y ≤ P y := by
      intro y
      exact le_trans (le_trans (le_trans
        (le_add_of_nonneg_right (sum_nonneg fun t _ => Δ_nonneg h t y))
        (le_add_of_nonneg_right (d0 y)))
        (le_add_of_nonneg_right (sum_nonneg fun t _ => Δ_nonneg h t y))) (budget y)
    have P0 := fun y => (b0 y).trans (bP y)
    rw [insert_union,prod_insert xl,mul_assoc]
    refine (step h P0 first (fun e => lt_irrefl x (first x e)) b b0 bP).trans
      (mul_le_mul_of_nonneg_left ?_ (H_nonneg h P0 x))
    apply ih (fun t ht => left t (mem_insert_of_mem ht)) _
      (fun y => add_nonneg (b0 y) (Δ_nonneg h x y))
    · simpa only [sum_insert xl,add_assoc] using budget
    · simpa only [sum_insert xl,add_assoc] using charge

#print axioms hyp_with_dummy
#print axioms staged
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model

import Uniform2752InteriorHistoryDiscount
import Uniform2752InteriorHistoryBridge

/-! A slice fixes the external token data and sums over monomials
and labels together. Slices may use different layouts. The cover
is pointwise on original draws and may overlap after relaxation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch RootElim
open _root_.Alias29.Digest (Ticket)

variable {k : Fin 3} {q : ℕ} {X : Type}

abbrev Draw (q : ℕ) := Bucket q → Ticket → ℚ

def normalized (k : Fin 3) (f : Draw q) : ℚ :=
  avg (fun a => avg (f a)) * ((16 * 2^k.val : ℚ)^q * 2^200)

theorem normalized_cover {S : Finset X} {f : Draw q} {g : X → Draw q} {cost : X → ℚ}
    (cover : ∀ a r, f a r ≤ ∑ x ∈ S, g x a r)
    (each : ∀ x ∈ S, normalized k (g x) ≤ cost x) :
    normalized k f ≤ ∑ x ∈ S, cost x := by
  have le : normalized k f ≤ normalized k (fun a r => ∑ x ∈ S, g x a r) :=
    mul_le_mul_of_nonneg_right (Law.avg_mono fun a => Law.avg_mono (cover a)) (by positivity)
  refine le.trans ?_
  unfold normalized
  simp_rw [avg_fsum]
  rw [sum_mul]
  exact sum_le_sum each

/-- A support injection is checked before erasing any negative tests.
Only the positive event needs an unconditional probability bound. -/
theorem inject_cover {J : Type} (S : Finset X) (T : Finset J)
    (mass : X → ℚ) (g : J → ℚ) (tag : X → J)
    (pos : ∀ j ∈ T, 0 ≤ g j)
    (into : ∀ x ∈ S, mass x ≠ 0 → tag x ∈ T)
    (inj : ∀ x ∈ S, mass x ≠ 0 → ∀ y ∈ S, mass y ≠ 0 → tag x = tag y → x = y)
    (cost : ∀ x ∈ S, mass x ≠ 0 → mass x ≤ g (tag x)) :
    ∑ x ∈ S, mass x ≤ ∑ j ∈ T, g j := by
  let U := S.filter fun x => mass x ≠ 0
  have eq : ∑ x ∈ U, mass x = ∑ x ∈ S, mass x := by
    refine sum_subset (filter_subset _ _) fun x hx out => ?_
    exact Classical.byContradiction fun ne => out (mem_filter.mpr ⟨hx,ne⟩)
  have sub : U.image tag ⊆ T := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact into x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have unique : Set.InjOn tag U := fun x hx y hy =>
    inj x (mem_filter.mp hx).1 (mem_filter.mp hx).2 y (mem_filter.mp hy).1 (mem_filter.mp hy).2
  rw [← eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun j hj _ => pos j hj))
  rw [sum_image unique]
  exact sum_le_sum fun x hx => cost x (mem_filter.mp hx).1 (mem_filter.mp hx).2

variable {ι ρ Ω Λ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
    {M : Model ι ρ} {I : Finset ρ}

theorem slice_bound (D : M.Histories I Ω Λ) (p : Ω → ι → ℚ)
    (g : Ω → Draw q) (f : Draw q) (common cap : ℚ) (nn : 0 ≤ common)
    (cover : ∀ a r, f a r ≤ ∑ x ∈ D.W, g x a r)
    (positive : ∀ x ∈ D.W, normalized k (g x) ≤ common *
      ((∏ t ∈ I, M.κ t ((D.plan x).terms t)) * ∏ y ∈ (D.plan x).present, p x y))
    (paid : D.mass p ≤ cap) : normalized k f ≤ common * cap := by
  have bound := mul_le_mul_of_nonneg_left paid nn
  unfold Model.Histories.mass at bound
  rw [mul_sum] at bound
  exact (normalized_cover cover positive).trans bound

#print axioms normalized_cover
#print axioms inject_cover
#print axioms slice_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History

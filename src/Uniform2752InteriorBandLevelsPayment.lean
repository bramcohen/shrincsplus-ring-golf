import Uniform2752InteriorBandLevels

/-! Finite obligations for the mixed first-root term. No table
entries for more named small donors than list positions are needed. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve
open Finset BandSites Columns Large Large.Direct RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Family
variable {ι : Type} [Fintype ι] (g : Family ι) (w : Target)

set_option maxHeartbeats 1200000

theorem levels_payment {T : Finset ι} {x : ι → Arc} (directPart : g.DirectPart T x)
    {H : Slot → ℚ} {P : ι → ℚ} (h : (g.layout w).model.Hyp H P)
    (D : Finset Slot) (r fee : ℚ) (small : Finset ι)
    (d : Menu) (l : Finset Arc → Small.Lists ι)
    (cover : ∀ m ∈ g.markers g.first, ∃ S ∈ d.sets, m ∈ (l S).group)
    (fit : ∀ S ∈ d.sets, (l S).Fits (g.layout w) w g.early T small (g.weight w r T x))
    (sites : ∀ S ∈ d.sets, ∃ v : Fin (d.count S) ≃ (l S).donors, ∀ j,
      (g.layout w).atSite (v j) = tailSite w g.first g.early (d.arc S j) ∧
        (v j).val ∉ T)
    (b : ℕ) (bd : ∀ S ∈ d.sets, d.count S ≤ b)
    (rates : Rates)
    (pos : ∀ j ≤ 7, ∀ i ≤ b, ∀ R ∈ (d.picks i).image restOf, ∀ s, 0 ≤ rates j i R s)
    (pay : ∀ i ≤ b, ∀ p ∈ d.picks i, ∀ z ≤ (l p.1).k,
      ∀ s ≤ 128, (i = 0 → s = 0) →
      (missing (restOf p)).card - s ≤ (missing p.1).card →
        (Nat.choose (i+z) i : ℚ) * (l p.1).price z / 26^(i+z) ≤
          rates (min 7 (i+z)) i (restOf p) s)
    (cap : ∀ j ≤ 7, ∑ i ∈ range (b+1), row d rates j i ≤ fee) :
    (g.frame w).Payment (g.layout w) D false fee r := by
  have valid (i : ℕ) (p : Pick i) (hp : p ∈ d.picks i) : i ≤ b := by
    by_contra! gt
    rw [no_picks d bd gt] at hp
    exact notMem_empty p hp
  have nonneg (j : ℕ) (hj : j ≤ 7) (i : ℕ) (R : Finset Arc)
      (hr : R ∈ (d.picks i).image restOf) : ∀ s, 0 ≤ rates j i R s := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    exact pos j hj i (valid i p hp) _ (mem_image_of_mem _ hp)
  have f0 (i z : ℕ) (R : Finset Arc) (hr : R ∈ (d.picks i).image restOf) (s : ℕ) :
      0 ≤ level rates i z R s :=
    div_nonneg (mul_nonneg (nonneg _ (min_le_left _ _) i R hr s) (by positivity))
      (Nat.cast_nonneg _)
  refine g.sieve_payment w directPart h D r fee small d l cover fit sites _ f0 ?_
    (fun n _ => levels_bound d rates b fee bd nonneg cap n)
  intro i z p hp s hs plain gap
  by_cases hz : z ≤ (l p.1).k
  · have le := pay i (valid i p hp) p hp z hz s hs plain gap
    have cp : 0 < (Nat.choose (i+z) i : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : i ≤ i+z)
    rw [div_le_iff₀ (by positivity),mul_comm (Nat.choose (i+z) i : ℚ)] at le
    exact (le_div_iff₀ cp).mpr le
  have zero : (l p.1).price z = 0 := by
    simp [Small.Lists.price,Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hz)]
  rw [zero]
  exact f0 i z _ (mem_image_of_mem _ hp) s

#print axioms levels_payment

end Family
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve

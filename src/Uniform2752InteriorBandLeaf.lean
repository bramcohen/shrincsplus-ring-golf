import Uniform2752InteriorBandClipped

/-! One occupied large-site choice pays for the entire event
when the remaining sites have enough total weight. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words
open Finset Uniform2752InteriorBandValue
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem leaf {X : Type} (w : X → ℕ) (d : ℕ) (S B : Finset X)
    (sep : Disjoint S B) (left u : ℕ) (pos : 0 < left) (hu : 0 < u)
    (enough : left ≤ ∑ x ∈ S, w x)
    (F : Finset (Finset X)) (c : Finset X → ℚ) (c0 : ∀ m ∈ F, 0 ≤ c m)
    (covers : ∀ J ∈ supports d S, B ∪ J ∈ F ∧
      (↑(min u (cdiv (mass w d J * u) (left^d))) : ℚ) / u ≤ c (B ∪ J)) :
    1 ≤ ∑ m ∈ F, c m := by
  have inj : Set.InjOn (fun J => B ∪ J) ↑(supports d S) := by
    have recover (J : Finset X) (hJ : J ∈ supports d S) : (B ∪ J) \ B = J := by
      have sub := mem_powerset.mp (mem_filter.mp hJ).1
      ext x
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,fun h =>
        ⟨Or.inr h,disjoint_left.mp sep (sub h)⟩⟩
    intro J hJ K hK e
    exact (recover J hJ).symm.trans ((congrArg (fun m => m \ B) e).trans (recover K hK))
  have sub : (supports d S).image (fun J => B ∪ J) ⊆ F :=
    image_subset_iff.mpr fun J hJ => (covers J hJ).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun m h _ => c0 m h))
  rw [sum_image inj]
  refine clipped w d S left pos enough _ fun J hJ => le_trans ?_ (covers J hJ).2
  simpa only [Nat.cast_pow] using rounded (mass w d J) u (left^d) hu (pow_pos pos _)

#print axioms leaf
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words

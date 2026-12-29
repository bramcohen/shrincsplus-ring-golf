import Mathlib

/-! Group the expansion of the small-marker power by the set of
distinct sites actually used. The empty word is included. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X : Type} (w : X → ℕ) (d : ℕ) (S : Finset X)

def words := Fintype.piFinset fun _ : Fin d => S

def used {d : ℕ} (f : Fin d → X) := univ.image f

theorem mem {f : Fin d → X} : f ∈ words d S ↔ used f ⊆ S := by
  simp [words,Fintype.mem_piFinset,used,image_subset_iff]

def mass := ∑ f ∈ (words d S).filter (fun f => used f = S), ∏ i, w (f i)

theorem expand :
    (∑ x ∈ S, w x)^d = ∑ f ∈ words d S, ∏ i, w (f i) := by
  simpa only [prod_const,card_univ,Fintype.card_fin,words] using
    prod_univ_sum (fun _ : Fin d => S) (fun _ x => w x)

theorem fiber {J : Finset X} (sub : J ⊆ S) :
    (words d S).filter (fun f => used f = J) =
    (words d J).filter (fun f => used f = J) := by
  ext f
  rw [mem_filter,mem_filter,mem,mem]
  exact ⟨fun h => ⟨h.2.subset,h.2⟩,fun h => ⟨h.1.trans sub,h.2⟩⟩

def supports := S.powerset.filter fun J => J.card ≤ d

theorem sum_mass : (∑ x ∈ S, w x)^d = ∑ J ∈ supports d S, mass w d J := by
  have fit (f : Fin d → X) (hf : f ∈ words d S) : used f ∈ supports d S :=
    mem_filter.mpr ⟨mem_powerset.mpr ((mem d S).mp hf),card_image_le.trans (by simp)⟩
  rw [expand,← sum_fiberwise_of_maps_to fit]
  exact sum_congr rfl fun J hJ => by rw [fiber d S (mem_powerset.mp (mem_filter.mp hJ).1),mass]

#print axioms sum_mass
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Words

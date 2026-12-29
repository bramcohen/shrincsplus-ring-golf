import Uniform2752InteriorBandPolyCover
import Uniform2752InteriorBandFitWidth
import Uniform2752InteriorBandThin

/-! If the occupied intervals cover enough cells, the ordinary
antichain terms supported on occupied sites pay at least one. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
open Finset Uniform2752InteriorBandTariff Columns.Fanout
open scoped Classical
set_option autoImplicit false

theorem grid_cover {X : Type} {k : X → Key} {S : Finset X}
    (validAt : ∀ x ∈ S, Grid.valid (k x)) (inj : Set.InjOn k S)
    (K : Consts) (q left : ℕ) (hu : 0 < K.weight)
    (check : Words.complete K q left = true)
    (F : Finset (Finset X)) (c : Finset X → ℚ) (c0 : ∀ m ∈ F, 0 ≤ c m)
    (pay : ∀ m ⊆ S, antichain k m → m.card ≤ 4 → ∀ J v,
      Words.represents (weight k) m J → (J,v) ∈ polynomial K q left →
      m ∈ F ∧ (v : ℚ) / K.weight ≤ c m)
    (occupied : Finset X) (sub : occupied ⊆ S)
    (enough : left ≤ (occupied.biUnion (Grid.segment ∘ k)).card) :
    1 ≤ ∑ m ∈ F.filter (fun m => m ⊆ occupied), c m := by
  let U := thin k occupied
  have us : U ⊆ S := (thin_sub k occupied).trans sub
  have anti := thin_anti k occupied
  let price := fun m => if m ∈ F then c m else 0
  have pos (m) (_ : m ⊆ U) : 0 ≤ price m := by
    unfold price
    split
    · exact c0 _ ‹_›
    exact le_rfl
  have pool (x) (_ : x ∈ U) := Grid.choices_width (kind (k x))
  have fits := Grid.fits_width (k := k) (S := U)
    (fun x hx => validAt x (us hx)) (inj.mono us)
  have h := Words.polynomial_cover (weight k) K q left price U hu pos pool fits
    (thin_weight k occupied enough) check (by
      intro m hm sz J v rep emitted
      have am : antichain k m := fun x hx y hy => anti x (hm hx) y (hm hy)
      obtain ⟨mem,le⟩ := pay m (hm.trans us) am sz J v rep emitted
      simpa only [price,if_pos mem] using le)
  change 1 ≤ ∑ m ∈ U.powerset, if m ∈ F then c m else 0 at h
  rw [← sum_filter] at h
  refine h.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun m hm _ => c0 m (mem_filter.mp hm).1))
  intro m hm
  obtain ⟨subU,mem⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨mem,(mem_powerset.mp subU).trans (thin_sub k occupied)⟩

#print axioms grid_cover
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later

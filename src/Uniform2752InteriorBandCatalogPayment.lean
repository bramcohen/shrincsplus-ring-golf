import Uniform2752InteriorBandCatalog
import Uniform2752InteriorBandLevelsPayment

/-! Mixed first-root payment from an indexed catalog and the finite
per-record price checks. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve
open Finset BandSites Columns Large Large.Direct RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Family
variable {ι : Type} [Fintype ι] (g : Family ι) (w : Target)

namespace Catalog
variable {g : Family ι} {J : Finset ι} {x : ι → Arc} (c : Catalog g J x)
set_option maxHeartbeats 1200000

theorem payment {H : Slot → ℚ} {P : ι → ℚ} (h : (g.layout w).model.Hyp H P)
    (D : Finset Slot) (r fee : ℚ)
    (b : ℕ) (bd : ∀ S ∈ c.sets, c.menu.count S ≤ b)
    (rates : Rates)
    (pos : ∀ j ≤ 7, ∀ i ≤ b, ∀ R ∈ (c.menu.picks i).image restOf, ∀ s, 0 ≤ rates j i R s)
    (pay : ∀ i ≤ b, ∀ p ∈ c.menu.picks i, ∀ z ≤ (c.batch p.1).k,
      ∀ s ≤ 128, (i = 0 → s = 0) →
      (missing (restOf p)).card - s ≤ (missing p.1).card →
        (Nat.choose (i+z) i : ℚ) * ((c.batch p.1).lists r).price z / 26^(i+z) ≤
          rates (min 7 (i+z)) i (restOf p) s)
    (cap : ∀ j ≤ 7, ∑ i ∈ range (b+1), row c.menu rates j i ≤ fee) :
    (g.frame w).Payment (g.layout w) D false fee r := by
  refine g.levels_payment w c.direct h D r fee Jᶜ c.menu (fun S => (c.batch S).lists r)
    ?_ (fun S _ => (c.batch S).fits w r) (fun S _ => c.sites w r S) b bd rates pos pay cap
  intro m hm
  obtain ⟨S,hS,p,hp,eq⟩ := c.cover m hm
  exact ⟨S,hS,mem_image.mpr ⟨p,hp,eq⟩⟩

#print axioms payment
end Catalog

end Family
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve

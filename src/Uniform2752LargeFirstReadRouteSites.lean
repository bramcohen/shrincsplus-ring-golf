import Uniform2752LargeFirstReadRowFrame
import Uniform2752LargeFirstPaidLabels

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh UnionLaw BoundaryFrame
open Contacts.Sieve.Large Contacts.Sieve.Small
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000

variable {L : Type} {q h : ℕ} {t : Timeline} {c : Change}
    (k : Fin 3) (r : Ticket) (j : ℕ) (δ : Fin h → Shift)
    (xs : List Arc) (ys : List Marker) (M : Fin 11 → Miss) (T : ℕ → Terms)
    (m : ↥(routeDates (Event.path k r) j M xs) → Refresh.Pick)

local notation "pathR" => Event.path k r
local notation "roots" => routeDates pathR j M xs
local notation "sites" => footprint pathR roots m

theorem route_sites
    (D : Finset (RowData k q h t c L (↥sites) (Contacts.Sieve.Small.Pick xs ys)))
    (early : j < 36) (en : Enumerated xs) (pos : ∀ a ∈ ys, inside a)
    (mem : m ∈ plans pathR roots j T)
    (markers : ∀ i ∈ D, ∀ z, (frame pathR j).marker (bundle45 k i.1.1)
      (j+1) (age xs ys z) (coordX xs ys z) (i.2.2 z))
    (ordinary : ∀ i ∈ D, realizes (bundle45 k i.1.1) sites i.2.1)
    (inj : ∀ i ∈ D, Function.Injective i.1.2.2.1)
    (shift : ∀ i ∈ D, ∀ g, (bundle45 k i.1.1).pos (i.1.2.2.1 g) 44 - (pathR).site 44 =
      0 + siteOf (δ g)) :
    PlacedRows k r j (age xs ys) (coordX xs ys) δ D := by
  have live := route_live pathR j M xs
  refine ⟨early,?_,fun _ hv => footprint_date live mem hv,
    fun _ hv => (footprint_apart mem hv).2,markers,ordinary,shift,?_⟩
  · intro z
    cases z <;> simp only [age] <;> omega
  intro i hi
  refine dated_inj pathR (bundle45 k i.1.1) (markerDate j (age xs ys)) i.2.2 i.1.2.2.1
    δ roots T m i.2.1 live mem (ordinary i hi) (shift i hi) (inj i hi) ?_ ?_
  · intro z
    exact paid_clear en pos z (markers i hi z) M false T m mem
  intro z time
  exact marker_not_guard early pos z (markers i hi z) (g := i.1.2.2.1)
    (fun g => guard_residue pathR _ _ (shift i hi g)) time

#print axioms route_sites
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff

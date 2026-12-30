import Uniform2752LargeFirstTrialKeys
import Uniform2752RetainedPrefixPoints

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Retained.Prefix Finset SweepMatrix Contacts Paths Batch Donor UnionLaw Refresh Contacts.Sieve.Large
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

variable {q h : ℕ} {L Y Z : Type} [Fintype L] [Fintype Y]
    (P : Plan q) (k : Fin 3) (j : ℕ) (t : Timeline)
    (S : Finset (Fin q)) (δ : Fin h → Shift)
    (r : Ticket) (M : Fin 11 → Miss)
    (names : Draws k q → L → Finset Y) (live : Draws k q → L → Prop)
    (keep : L → (xs : List Arc) → Fin xs.length → Fin q → Prop)
    (xs : List Arc)
    (m : ↥(routeDates (Event.path k r) j M xs) → Refresh.Pick)
    (a : Fin (P.len xs) → Contacts.Sieve.Small.Marker)

def keyInterval (arrive : Z → Interval) : Keys P k j r M xs m a h Z → Interval :=
  Sum.elim (fun z => markerPoint (BoundaryFrame.frame (Event.path k r) j)
      (j+1) (Contacts.Sieve.Small.age xs (List.ofFn a) z)
      (Contacts.Sieve.Small.coordX xs (List.ofFn a) z))
    (Sum.elim (fun z => atPoint z.val.1 z.val.2)
      (Sum.elim (fun z => guardPoint (Event.path k r) (siteOf (δ z))) arrive))

variable (get : Y → Z → Fin q)

theorem key_witness
    (arrive : Z → Interval) (dir : Z → ℕ → Bool)
    (i : Joint P k j r M xs m a h L Y)
    (hi : i ∈ jointRecords P k j t S δ r M names live keep xs m a)
    (read : ∀ z, (arrive z).witness (paths45 k i.1.1 (get i.1.2.2.2 z)) (dir z))
    (z : Keys P k j r M xs m a h Z) :
    (keyInterval P k j δ r M xs m a arrive z).witness
      (paths45 k i.1.1 (keyName P k j r M xs m a get i z))
      (Sum.elim (fun _ => fun _ => false)
        (Sum.elim (fun _ => fun _ => false) (Sum.elim (fun _ => fun _ => false) dir)) z) := by
  obtain ⟨⟨_,guards,_⟩,_,_,_,_,ordinary,markers⟩ :=
    sites_of_record P k j t S δ r M names live keep xs m a i.1 i.2.1 i.2.2 hi
  rcases z with z|z|z|z
  · exact marker_witness (paths45 k i.1.1) (i.2.2 z) _ _ _ _ (markers.1 z)
  · exact point_witness _ _ _ _ (ordinary z)
  · exact guard_witness (paths45 k i.1.1) (i.1.2.2.1 z) _ _ (guards.2.2 z)
  exact read z

#print axioms key_witness
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff

import Uniform2752LargeFirstTrialRecords

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Batch Donor UnionLaw Refresh Contacts.Sieve.Large
open InteriorFold.Bands.Boundary
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {q h : ℕ} {L Y : Type} [Fintype L] [Fintype Y]

variable (P : Plan q) (k : Fin 3) (j : ℕ) (t : Timeline)
    (S : Finset (Fin q)) (δ : Fin h → Shift)
    (r : Ticket) (M : Fin 11 → Miss)
    (names : Draws k q → L → Finset Y) (live : Draws k q → L → Prop)
    (keep : L → (xs : List Arc) → Fin xs.length → Fin q → Prop)

variable (xs : List Arc)
    (m : ↥(routeDates (Event.path k r) j M xs) → Refresh.Pick)
    (a : Fin (P.len xs) → Contacts.Sieve.Small.Marker)

abbrev trialSites (k : Fin 3) (j : ℕ) (r : Ticket) (M : Fin 11 → Miss)
    (xs : List Arc) (m : ↥(routeDates (Event.path k r) j M xs) → Refresh.Pick) :=
  footprint (Event.path k r) (routeDates (Event.path k r) j M xs) m

variable (row : TrialRow k q h L Y)
    (f : ↥(trialSites k j r M xs m) → Fin q)
    (e : Contacts.Sieve.Small.Pick xs (List.ofFn a) ↪ Fin q)

theorem sites_of_record (hr : (row,f,e) ∈ jointRecords P k j t S δ r M names live keep xs m a) :
    (row.2.2.2 ∈ names row.1 row.2.1 ∧ positioned (relSites k (r,row.1)) 0 row.2.2.1 δ ∧
      live row.1 row.2.1) ∧
    f ∈ legalLabels q (trialSites k j r M xs m) ∧
    (∀ l, (row.1 l).1 = Event.owner k r ↔ l ∈ S) ∧
    tapeCounts (bundle45 k row.1) (Event.path k r) t ∧
    (∀ z : Fin 11, Slots.pass j z (M z) (t.state z.castSucc) (t.state z.succ)) ∧
    (∀ u : ↥(trialSites k j r M xs m), ((bundle45 k row.1).pos (f u) u.val.1).val = u.val.2) ∧
      hitMarker P k j r keep xs a row.1 row.2.1 e := by
  simp only [jointRecords,Retained.Prefix.pairs,trials,Retained.Prefix.outer,
    mem_filter,mem_product,mem_univ,true_and,and_true] at hr
  obtain ⟨⟨outer,legal⟩,⟨⟨same,counts,passes⟩,hit⟩,markers⟩ := hr
  refine ⟨outer,legal,?_,counts,passes,hit,markers⟩
  intro l
  rw [← same]
  simp only [centerSet,mem_filter,mem_univ,true_and]

theorem fixed_name (a₀ : Fin 6) (en : Enumerated xs) (tag : nearTag xs = a₀.val+1)
    (l : Fin q) (v : Draws k q)
    (hit : hitMarker P k j r (nearTest a₀) xs a v l e) :
    e (.inl (tag_index en a₀ tag).choose) = l := by
  have h := hit.2 (tag_index en a₀ tag).choose
  rw [nearTest,dif_pos ⟨en,tag⟩] at h
  exact h rfl

#print axioms sites_of_record
#print axioms fixed_name
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff

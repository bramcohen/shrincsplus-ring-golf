import Uniform2752LargeFirstMarkerTrials
import Uniform2752LargeFirstNamedTag

/-! RetainedContact2752 §1. A common sum over guard assignments,
large lists, footprints and marker injections for each account. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Batch Donor UnionLaw Refresh Contacts.Sieve.Large
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {q h : ℕ} (P : Plan q) (k : Fin 3) (j : ℕ) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (δ : Fin h → Shift)
    (D : Finset (List Arc)) (r : Ticket) (v : Fin q → Tape45 (Event.width k))
    (M : Fin 11 → Miss)

def trialWeight (d : ℕ) (keep : (xs : List Arc) → Fin xs.length → Fin q → Prop) : ℚ :=
  (∑ g : Fin h → Fin q, if positioned (relSites k (r,v)) 0 g δ then
    ∑ xs ∈ D with nearTag xs = d,
      footprintFee k j xs t r M S K T v *
        markerTrials (BoundaryFrame.frame (Event.path k r) j) (bundle45 k v) (j+1)
          xs (P.len xs) (P.need xs) (keep xs)
    else 0) / (Fintype.card (Fin q → Tape45 (Event.width k)) : ℚ)

def nearTest (a : Fin 6) (l : Fin q) (xs : List Arc) (i : Fin xs.length) (y : Fin q) :=
  if h : Enumerated xs ∧ nearTag xs = a.val+1 then
    i = (tag_index h.1 a h.2).choose → y = l
  else False

theorem zero_trials :
    tagWeight P k j t S K T δ D 0 r v M =
      trialWeight P k j t S K T δ D r v M 0 (fun _ _ _ => True) := by
  unfold tagWeight trialWeight
  simp only [raw_factor,route_trials,BoundaryFrame.original]

theorem near_trials (a : Fin 6) (e : Bool) (l : Fin q)
    (en : ∀ xs ∈ D, Enumerated xs) :
    exitWeight P k j t S K T δ D a r v M e l =
      trialWeight P k j t S K T δ D r v M (a.val+1) (nearTest a l) *
        BoundaryFrame.exitShare (Event.path k r) j a (bundle45 k v) l e := by
  unfold exitWeight namedTag trialWeight
  refine congrArg (· * _) (congrArg (· / _) (sum_congr rfl fun g _ => ?_))
  split
  · refine sum_congr rfl fun xs hx => ?_
    obtain ⟨mem,tag⟩ := mem_filter.mp hx
    have h := And.intro (en xs mem) tag
    simp only [namedFee,dif_pos h,named_trials]
    have eq : nearTest a l xs =
        fun i y => i = (tag_index h.1 a h.2).choose → y = l := by
      funext i y
      exact dif_pos h
    rw [eq]
  rfl

#print axioms zero_trials
#print axioms near_trials
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff

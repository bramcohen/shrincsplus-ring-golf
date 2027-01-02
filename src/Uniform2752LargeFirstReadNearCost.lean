import Uniform2752LargeFirstReadExitDate

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Batch Cases Refresh UnionLaw BoundaryFrame
open Contacts.Sieve.Large Contacts.Sieve.Small
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {q h : ℕ} (P : Plan q) (p : Tariff)
    (k : Fin 3) (j : ℕ) (t : Timeline) (S : Finset (Fin q)) (δ : Fin h → Shift)
    (r : Ticket) (M : Fin 11 → Miss) (d : Fin 6) (exit : Bool)
    (x : p.History k t (nearChange (Event.path k r) j d exit))
    (fallback : Fin q) (b : ℕ) (xs : List Arc)
    (m : ↥(routeDates (Event.path k r) j M xs) → Refresh.Pick)
    (a : Fin (P.len xs) → Marker)

local notation "pathR" => Event.path k r
local notation "changeR" => nearChange pathR j d exit
local notation "names" => p.nameSet k q t r changeR (fun l => assign l changeR) x
local notation "records" => jointRecords P k j t S δ r M names
  (exitTest k j r d exit) (nearTest d) xs m a

def hiddenNear (w : Path) (j : ℕ) (d : Fin 6) (xs : List Arc) (ys : List Marker)
    (z : Contacts.Sieve.Small.Pick xs ys) :=
  initialZeros w j (d.val+1) ∧ ∃ en : Enumerated xs, ∃ tag : nearTag xs = d.val+1,
    z = .inl (tag_index en d tag).choose

def nearCost :=
  jointCost P p k j t S δ r M changeR (fun l => assign l changeR) x xs m a
    fallback (fun _ : Declines pathR j d exit => j+1+d.val) (fun l _ => l)
    (hiddenNear pathR j d xs (List.ofFn a)) b

theorem near_bound (T : ℕ → Terms) (early : j < 36) (en : Enumerated xs)
    (tag : nearTag xs = d.val+1)
    (mem : m ∈ plans pathR (routeDates pathR j M xs) j T)
    (pos : a ∈ Contacts.Sieve.Small.supported (P.len xs) univ)
    (adm : FirstCover.admissible k q b t) :
    ((records).card : ℚ) / Fintype.card (Draws k q) ≤
      Retained.Prefix.share (Event.width k) q S.card *
        nearCost P p k j t S δ r M d exit x fallback b xs m a := by
  let z : Contacts.Sieve.Small.Pick xs (List.ofFn a) := .inl (tag_index en d tag).choose
  have time : markerDate j (age xs (List.ofFn a)) z = j+1+d.val := by
    simp only [markerDate,z,age,(tag_index en d tag).choose_spec.1]
  have facts := sites_of_record P k j t S δ r M names (exitTest k j r d exit) (nearTest d) xs m a
  have marks : ∀ i ∈ records, hitMarker P k j r (nearTest d) xs a i.1.1 i.1.2.1 i.2.2 :=
    fun i hi => (facts i.1 i.2.1 i.2.2 hi).2.2.2.2.2.2
  have active : ∀ i ∈ records, exitTest k j r d exit i.1.1 i.1.2.1 :=
    fun i hi => (facts i.1 i.2.1 i.2.2 hi).1.2.2
  have label : ∀ i ∈ records, i.2.2 z = i.1.2.1 :=
    fun i hi => fixed_name P k j r xs a i.2.2 d en tag _ _ (marks i hi)
  have atSite := fun i hi => near_site P k j r xs a i.2.2 d en tag _ _ (marks i hi)
  refine joint_bound P p k j t S δ r M changeR (fun l => assign l changeR) x
    (exitTest k j r d exit) (nearTest d) xs m a fallback
    (fun _ : Declines pathR j d exit => j+1+d.val) (fun l _ => l)
    (hiddenNear pathR j d xs (List.ofFn a)) b T early en mem pos adm
    (fun _ => by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    exact assign_fits early d exit (atSite i hi) (exit_live_of_test k j r d _ _ exit (active i hi))
  · intro i hi n
    exact Rank.decline_witness _ _ _ ((at_arrival_iff (by omega) (atSite i hi)).mpr n.property.1)
      ((active i hi n.property.1).trans n.property.2)
  · intro u
    refine ⟨z,time.trans (forced_start (x := x) (r := r) u _ (by omega)
      (near_fixed pathR j d exit u)).symm,?_⟩
    intro i hi
    rw [Reads.assigned_fixed]
    exact label i hi
  · exact fun _ => ⟨z,time,label⟩
  · intro i hi u
    apply Reads.safe_at_marker _ i _ i.1.2.1 exit rfl
    intro hit
    obtain ⟨dt,hl,run,bit⟩ := near_tie P k j r xs a i.2.2 en (inside_list pos) i.1.1 u
      d tag i.1.2.1 (marks i hi) exit (active i hi) _ rfl hit
    refine ⟨dt.trans_lt (by omega),hl,?_,bit⟩
    intro yes
    exact (near_forced pathR j d exit run yes).trans (congrArg Change.forced dt.symm)
  · rintro _ ⟨run,_,_,rfl⟩ i hi
    by_cases yes : exit = true
    · obtain ⟨u⟩ := forced_exists _ (near_forced pathR j d exit run yes)
      apply Reads.closed_fixed _ _ i u
      · exact (label i hi).trans (Reads.assigned_fixed u i.1.2.1 fallback).symm
      exact time.trans (forced_start (x := x) (r := r) u _ (by omega)
        (near_forced pathR j d exit run yes)).symm
    have no : exit = false := by exact Bool.eq_false_iff.mpr yes
    exact Reads.closed_decline _ _ i ⟨(),run,no⟩ (label i hi) time
  intro i hi u hu eq
  exact (label i hi).symm.trans ((congrArg (fun e => e z) eq).trans (label u hu))

#print axioms near_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff

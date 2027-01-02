import Uniform2752LargeFirstReadJointCost
import Uniform2752LargeFirstTrialTie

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
    (r : Ticket) (M : Fin 11 → Miss) (x : p.History k t .normal)
    (fallback : Fin q) (b : ℕ) (xs : List Arc)
    (m : ↥(routeDates (Event.path k r) j M xs) → Refresh.Pick)
    (a : Fin (P.len xs) → Marker)

local notation "names" => p.nameSet k q t r Change.normal (fun (_ : Unit) _ => none) x
local notation "records" => jointRecords P k j t S δ r M names
  (fun _ _ => True) (fun _ _ _ _ => True) xs m a

def zeroCost :=
  jointCost P p k j t S δ r M .normal (fun (_ : Unit) _ => none) x xs m a
    fallback (fun n : Empty => n.elim) (fun _ n => n.elim) (fun _ => False) b

theorem zero_bound (T : ℕ → Terms) (early : j < 36) (en : Enumerated xs)
    (tag : nearTag xs = 0)
    (mem : m ∈ plans (Event.path k r) (routeDates (Event.path k r) j M xs) j T)
    (pos : a ∈ Contacts.Sieve.Small.supported (P.len xs) univ)
    (adm : FirstCover.admissible k q b t) :
    ((records).card : ℚ) / Fintype.card (Draws k q) ≤
      Retained.Prefix.share (Event.width k) q S.card *
        zeroCost P p k j t S δ r M x fallback b xs m a := by
  refine joint_bound P p k j t S δ r M .normal (fun (_ : Unit) _ => none) x
    (fun _ _ => True) (fun _ _ _ _ => True) xs m a fallback (fun n : Empty => n.elim)
    (fun _ n => n.elim) (fun _ => False) b T early en mem pos adm
    (fun n => n.elim) ?_ (fun _ _ n => n.elim) (fun d => (normal_no_fixed d).elim)
    (fun n => n.elim) ?_ (fun _ bad => bad.elim) (fun _ _ _ _ _ => Subsingleton.elim _ _)
  · intro i hi z
    simp [compulsory]
  intro i hi z tie
  have mark := (sites_of_record P k j t S δ r M names (fun _ _ => True)
    (fun _ _ _ _ => True) xs m a i.1 i.2.1 i.2.2 hi).2.2.2.2.2.2
  exact (zero_apart P k j r xs a i.2.2 en (inside_list pos) i.1.1 z
    (fun (_ : Unit) _ _ _ => True) i.1.2.1 tag mark _ rfl tie).elim

#print axioms zero_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff

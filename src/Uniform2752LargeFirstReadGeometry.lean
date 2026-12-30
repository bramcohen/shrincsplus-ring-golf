import Uniform2752LargeFirstReadValidity

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {G N L : Type} {q h : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
  {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
  {A : Finset (ℕ × ℕ)} (age src : G → ℕ) (endSite : Fin h → ℕ)

def observationDate (A : Finset (ℕ × ℕ)) (h : ℕ) (age : G → ℕ) :
    Observations G (↥A) h → ℕ :=
  Sum.elim age (Sum.elim (fun v => v.val.1) (fun _ => 44))

def observationSite (A : Finset (ℕ × ℕ)) (src : G → ℕ) (endSite : Fin h → ℕ) :
    Observations G (↥A) h → ℕ :=
  Sum.elim src (Sum.elim (fun v => v.val.2) endSite)

def observationPoint (A : Finset (ℕ × ℕ)) (age src : G → ℕ) (endSite : Fin h → ℕ)
    (z : Observations G (↥A) h) :=
  atPoint (observationDate A h age z) (observationSite A src endSite z)

def isGuard {F : Type} : Observations G F h → Bool :=
  Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (fun _ => true))

variable (w : Path)

/-- Geometric tests, independent of the order of requests and of the names. -/
structure PositionedSites (A : Finset (ℕ × ℕ)) (age src : G → ℕ)
    (endSite : Fin h → ℕ) : Prop where
  first : ∀ z, age z ≤ 44 ∧ Donor.normalTarget w (age z) (src z)
  ordinary : ∀ v ∈ A, v.1 ≤ 45 ∧ v.2 ≠ Rank.arrivalSite w v.1 ∧ Donor.normalTarget w v.1 v.2
  guard : ∀ z, Donor.distant w 44 (endSite z)

variable (geom : PositionedSites w A age src endSite)
include geom

theorem observation_target (z : Observations G (↥A) h) :
    Reads.target w (observationPoint A age src endSite z) (isGuard z) := by
  rcases z with z|v|g
  · exact (geom.first z).2
  · exact (geom.ordinary v.val v.property).2.2
  exact geom.guard g

theorem observation_stop (z : Observations G (↥A) h) :
    observationDate A h age z ≤ 45 := by
  rcases z with z|v|g
  · exact (geom.first z).1.trans (by decide)
  · exact (geom.ordinary v.val v.property).1
  exact show 44 ≤ 45 by decide

#print axioms observation_target
#print axioms observation_stop
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff

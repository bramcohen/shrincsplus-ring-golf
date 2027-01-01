import Uniform2752LargeFirstReadFirstFalling
import Uniform2752LargeFirstReadBoardWeight

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Contacts.Sieve.Large Contacts.Sieve.Small
namespace Board
variable {q h : ℕ} {P : Plan q} {D : Finset (Bundle P)}
    {F N : Type} [DecidableEq F] [DecidableEq N] {t : Timeline} {c : Change}
local notation "X" => Board t c (Markers D) F N h

theorem positions_card (y : Bundle P) :
    Fintype.card (Positions y) = y.1.length + P.len y.1 := by
  simp [Positions,Contacts.Sieve.Small.Pick]

theorem marker_falling (w : Path) (j r : ℕ)
    (p : X → ℚ) (nn : ∀ x, 0 ≤ p x)
    (cap : ∀ z, p (mark z) ≤ ((r-earlier w j z : ℕ) : ℚ) / 2048)
    (y : Bundle P) (hy : y ∈ D) :
    Donor.plain p (firstSites D y) ≤
      (fallNat r (y.1.length + P.len y.1) : ℚ) / 2048^(y.1.length + P.len y.1) := by
  rw [firstSites,dif_pos hy,← positions_card y]
  let v : Positions y → X := fun z => mark (includeMark hy z)
  have inj : Function.Injective v :=
    fun _ _ eq => (includeMark hy).injective (Sum.inl.inj (Sum.inl.inj eq))
  exact Donor.first_falling v inj p nn r (fun z => priority (atMarker w j y z))
    (fun z => cap (includeMark hy z))

theorem start_age (k : Fin 3) (w : Path) (j : ℕ) {y : Bundle P} (live : firstLive P k j w y) :
    ∀ x ∈ y.1, 7-k.val ≤ j+1+x.1.val := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
  exact live.2 (.inl i)

#print axioms marker_falling
#print axioms start_age
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff

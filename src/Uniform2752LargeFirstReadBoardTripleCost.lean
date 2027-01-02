import Uniform2752LargeFirstReadBoardEdges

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

theorem triple_cost (k : Fin 3) (w : Path) (j r : ℕ)
    (p : X → ℚ) (nn : ∀ x, 0 ≤ p x)
    (cap : ∀ z, p (mark z) ≤ ((r-earlier w j z : ℕ) : ℚ) / 2048)
    (y : Bundle P) (hy : y ∈ D) (live : firstLive P k j w y)
    (len : y.1.length = 3) (nil : P.len y.1 = 0) :
    0 ≤ firstWeight P k j w 1 y * Donor.plain p (firstSites D y) ∧
    firstWeight P k j w 1 y * Donor.plain p (firstSites D y) ≤ (fallNat r 3 : ℚ) / 2048^3 := by
  letI : IsEmpty (Fin (P.len y.1)) := ⟨fun i => by have := i.isLt; omega⟩
  have one : firstWeight P k j w 1 y = 1 := by
    rw [firstWeight,if_pos live,one_mul]
    unfold factor listFee
    exact prod_of_isEmpty _
  rw [one,one_mul]
  refine ⟨prod_nonneg fun x _ => nn x,?_⟩
  have bound := marker_falling w j r p nn cap y hy
  rwa [len,nil,Nat.add_zero] at bound

#print axioms triple_cost
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff

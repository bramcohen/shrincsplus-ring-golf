import Uniform2752LargeFirstReadBoardArrayDirect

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

theorem array_cost (k : Fin 3) (w : Path) (j r : ℕ)
    (p : X → ℚ) (nn : ∀ x, 0 ≤ p x)
    (cap : ∀ z, p (mark z) ≤ ((r-earlier w j z : ℕ) : ℚ) / 2048)
    (y : Bundle P) (hy : y ∈ D) (live : firstLive P k j w y) :
    firstWeight P k j w 1 y * Donor.plain p (firstSites D y) * Sieve.Family.premium y.1.toFinset ≤
      (fallNat r (y.1.length + P.len y.1) : ℚ) / 2048^(y.1.length + P.len y.1) *
        Sieve.Family.premium y.1.toFinset * factor P y := by
  have pos : 0 ≤ Sieve.Family.premium y.1.toFinset := by
    unfold Sieve.Family.premium
    exact prod_nonneg fun x _ => zero_le_one.trans (Direct.surcharge_ge x)
  rw [firstWeight,if_pos live,one_mul,mul_assoc,mul_comm (factor P y)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (marker_falling w j r p nn cap y hy) pos) (factor_nn P y)

#print axioms array_cost
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff

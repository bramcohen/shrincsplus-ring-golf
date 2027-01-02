import Uniform2752LargeFirstReadBoardJointFront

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

variable [Fintype F] [Fintype N]

def clipped (k : Fin 3) (w : Path) (j : ℕ) (p : X → ℚ) : X → ℚ
  | .inl (.inl a) => if firstLive P k j w a.choice.val then p (mark a) else 0
  | _ => 0

theorem clipped_nn (k : Fin 3) (w : Path) (j : ℕ) (p : X → ℚ) (nn : ∀ z, 0 ≤ p z) :
    ∀ z, 0 ≤ clipped k w j p z := by
  rintro ((a|_)|_)
  · change 0 ≤ if firstLive P k j w a.choice.val then p (mark a) else 0
    split
    · exact nn _
    exact le_rfl
  · exact le_rfl
  exact le_rfl

theorem clip_heads (k : Fin 3) (w : Path) (j : ℕ) (p : X → ℚ) (e : X → X → ℚ)
    (H : ℚ) (d : X → ℚ)
    (step : Donor.namedHeads D (firstSites D) (firstWeight P k j w 1) (clipped k w j p) e H d) :
    Donor.namedHeads D (firstSites D) (firstWeight P k j w 1) p e H d := by
  intro S
  refine le_trans (le_of_eq ?_) (step S)
  refine sum_congr rfl fun y hy => ?_
  by_cases live : firstLive P k j w y
  · have same : Donor.plain p (firstSites D y) = Donor.plain (clipped k w j p) (firstSites D y) := by
      refine prod_congr rfl fun a ha => ?_
      obtain ⟨i,rfl⟩ := mem_firstSites hy ha
      exact (if_pos live).symm
    rw [same]
  rw [firstWeight,if_neg live,zero_mul,zero_mul,zero_mul,zero_mul]

#print axioms clip_heads
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff

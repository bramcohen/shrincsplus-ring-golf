import Uniform2754LightStockStripes

/-! UNTESTED. Three widths are needed for stages two through four. Stage one uses a subset of stage two, and stages five and six share a single width-independent rate. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad


def tenArrivals (T : Arrivals) : Arrivals := fun i b =>
  if b = 1 then T i 2 else if b ≤ 4 then T i b else T 0 5

theorem firstStripe_of_second (u q : ℕ) (T : FitMenu.WeightTable) (k : ℕ)
    (ok : FitMenu.limitedArrivalTile u 2 q (FitMenu.tailLimit 2) T k 0 = true) :
    FitMenu.limitedArrivalTile u 1 q (FitMenu.tailLimit 1) T k 0 = true := by
  simp only [FitMenu.limitedArrivalTile, List.all_eq_true, List.mem_range] at ok ⊢
  intro y hy z hz a ha c hc
  have incl : FitMenu.tailLimit 1 a ≤ FitMenu.tailLimit 2 a := by
    unfold FitMenu.tailLimit
    split <;> decide
  exact ok y hy z hz a ha c (by omega)

def TenStripes (t : Fin 28) (T : Arrivals) : Prop :=
  (∀ i b, 2 ≤ b → b ≤ 4 → ∀ k ≤ t.val+1, stripeTest t T i b k = true) ∧
  (∀ k ≤ t.val+1, stripeTest t T 0 5 k = true)

theorem TenStripes.all {t : Fin 28} {T : Arrivals} (ok : TenStripes t T)
    (i : Fin 3) (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 6) (k : ℕ) (hk : k ≤ t.val+1) :
    stripeTest t (tenArrivals T) i b k = true := by
  by_cases first : b = 1
  · subst b
    exact firstStripe_of_second (Event.width i) (t.val+1) (T i 2) k
      (ok.1 i 2 (by decide) (by decide) k hk)
  by_cases mid : b ≤ 4
  · simpa only [stripeTest, tenArrivals, if_neg first, if_pos mid] using
      ok.1 i b (by omega) mid k hk
  rcases (show b = 5 ∨ b = 6 by omega) with rfl | rfl <;> exact ok.2 k hk

#print axioms TenStripes.all
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

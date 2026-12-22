import Uniform2754LightCompactArrival

/-! UNTESTED. One independent Boolean check for each remaining count. The largest load fixes only the range of counts, never the radix used inside an individual check. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad


def compactTriple (T : ℕ → Arrivals) (r : ℕ) (i : Fin 3) : Bool :=
  compactStripe T i 2 r && compactStripe T i 3 r && compactStripe T i 4 r

def compactTen (T : ℕ → Arrivals) (r : ℕ) : Bool :=
  compactTriple T r 0 && compactTriple T r 1 && compactTriple T r 2 && compactStripe T 0 5 r

theorem TenStripes.of_compact {top : Fin 28} {T : ℕ → Arrivals}
    (ok : ∀ r ≤ top.val+1, compactTen T r = true) :
    TenStripes top (compactArrivals (top.val+1) T) := by
  simp only [compactTen, Bool.and_eq_true] at ok
  constructor
  · intro i b lo hi k hk
    apply compactStripe_sound top T i b k hk
    have h := (ok (top.val+1-k) (by omega)).1
    have row : compactTriple T (top.val+1-k) i = true := by
      fin_cases i
      · exact h.1.1
      · exact h.1.2
      · exact h.2
    simp only [compactTriple, Bool.and_eq_true] at row
    rcases (show b = 2 ∨ b = 3 ∨ b = 4 by omega) with rfl | rfl | rfl
    · exact row.1.1
    · exact row.1.2
    · exact row.2
  · intro k hk
    exact compactStripe_sound top T 0 5 k hk (ok _ (Nat.sub_le _ _)).2

#print axioms TenStripes.of_compact
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

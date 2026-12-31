import Uniform2754ChainRadiusProofJointShiftLightSums

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)
namespace Reuse
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later
set_option autoImplicit false

abbrev AgeMask := ℕ → Bool → Window → Bool
abbrev Pay := Paired.Duty.Numeric.Kernel
def fromPage (C u q m : ℕ) (X : Pay) (i : Bool) (w : Window) :=
  tableStep C u q (fun _ => X) m i w
def hybrid (C u q : ℕ) (F : Pay) (T : Table) (K : AgeMask) : ℕ → Pay
  | 0 => fun i _ w => if K 0 i w then F i true w else T 0 i true w
  | m+1 => fun i _ w => if K (m+1) i w then
      fromPage C u q m (hybrid C u q F T K m) i w
    else T (m+1) i true w

variable {C u q : ℕ} {F : Pay} {T : Table}
theorem page_mono (m : ℕ) (X Y : Pay)
    (le : ∀ a x, tagged q x → X a true x ≤ Y a true x)
    (i : Bool) (w : Window) (hw : tagged q w) :
    fromPage C u q m X i w ≤ fromPage C u q m Y i w := by
  simp only [fromPage, tableStep]
  exact sum_le_sum fun n _ => nextTagged C u _ q w i true _ X Y n hw le

theorem hybrid_cap (ok : TableOK C u q F T) (K : AgeMask)
    (m : ℕ) (hm : m ≤ 6) (i : Bool) (w : Window) (hw : tagged q w) :
    hybrid C u q F T K m i true w ≤ T m i true w := by
  induction m generalizing i w with
  | zero =>
    simp only [hybrid]
    split
    · exact ok.first i w hw
    · exact le_rfl
  | succ m ih =>
    simp only [hybrid]
    split
    · exact Nat.le_trans (page_mono (C := C) (u := u) m _ (T m)
        (fun a x hx => ih (by omega) a x hx) i w hw) (ok.later m hm i w hw)
    · exact le_rfl

theorem hybrid_ok (ok : TableOK C u q F T) (K : AgeMask) :
    TableOK C u q F (hybrid C u q F T K) := by
  constructor
  · intro i w hw
    simp only [hybrid]
    split
    · exact le_rfl
    · exact ok.first i w hw
  · intro m hm i w hw
    simp only [hybrid]
    split
    · exact le_rfl
    · exact Nat.le_trans (page_mono (C := C) (u := u) m (hybrid C u q F T K m) (T m)
        (hybrid_cap ok K m (by omega)) i w hw) (ok.later m hm i w hw)

theorem hybrid_refine (ok : TableOK C u q F T) (J K : AgeMask)
    (more : ∀ m i w, J m i w = true → K m i w = true)
    (m : ℕ) (hm : m ≤ 6) (i : Bool) (w : Window) (hw : tagged q w) :
    hybrid C u q F T K m i true w ≤ hybrid C u q F T J m i true w := by
  induction m generalizing i w with
  | zero =>
    by_cases h : J 0 i w = true
    · simp only [hybrid, if_pos h, if_pos (more _ _ _ h), le_refl]
    · simpa only [hybrid, if_neg h] using hybrid_cap ok K 0 hm i w hw
  | succ m ih =>
    by_cases h : J (m+1) i w = true
    · simp only [hybrid, if_pos h, if_pos (more _ _ _ h)]
      exact page_mono m _ _ (fun a x hx => ih (by omega) a x hx) i w hw
    · simpa only [hybrid, if_neg h] using hybrid_cap ok K (m+1) hm i w hw

theorem walk_hybrid (ok : TableOK C u q F T) (K : AgeMask)
    (m : ℕ) (hm : m ≤ 6) (i : Bool) (w : Window) (hw : tagged q w) :
    walk C u q F m i true w ≤ hybrid C u q F T K m i true w :=
  tableBound (hybrid_ok ok K) m hm i w hw

theorem hybrid_drop (m : ℕ) (i : Bool) (w : Window) :
    hybrid C u q F T (fun _ _ _ => false) m i true w = T m i true w := by
  cases m <;> simp [hybrid]

theorem hybrid_keep (m : ℕ) (i : Bool) (w : Window) (hw : tagged q w) :
    hybrid C u q F T (fun _ _ _ => true) m i true w = walk C u q F m i true w := by
  induction m generalizing i w with
  | zero => rfl
  | succ m ih =>
    simp only [hybrid, if_true, fromPage, tableStep, walk]
    apply le_antisymm
    · exact sum_le_sum fun n _ => nextTagged _ _ _ _ _ _ _ _ _ _ n hw
        (fun a x hx => (ih a x hx).le)
    · exact sum_le_sum fun n _ => nextTagged _ _ _ _ _ _ _ _ _ _ n hw
        (fun a x hx => (ih a x hx).ge)

#print axioms page_mono
#print axioms hybrid_cap
#print axioms hybrid_ok
#print axioms hybrid_refine
#print axioms walk_hybrid
#print axioms hybrid_drop
#print axioms hybrid_keep
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

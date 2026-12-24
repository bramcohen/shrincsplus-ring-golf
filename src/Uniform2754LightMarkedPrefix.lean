import Uniform2754LightMarkedAllocation
import Uniform2754LightTicketTiles

/-! UNTESTED. The last prefix uses the first-source prices. All other prefixes read only their own two tables. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def markedPrefixTile (t : Fin 28) (cuts : Thresholds) (first : Window → ℕ)
    (b : ℕ) (i : Fin 3) (T W : FitMenu.WeightTable) :=
  let A := TicketInputs.ofGrid t cuts first (fun _ _ _ _ => 0)
  let fee := if b = 7 then first else FitMenu.pairedPass (Event.width i) b (t.val+1) T W
  prefixTile (t.val+1) (A.ordinary i (b-1)) (A.wild i (b-1)) fee

def markedPrefixTotal (t : Fin 28) (b : ℕ) (i : Fin 3) (v : ℕ → ℕ → ℕ) (a : ℕ) :=
  let q := t.val+1
  let d := if b = 7 then 2^(192+144) else 2^192 * advanceUnit (Event.width i) b q (H q)
  rowOk (tileTotal q v, d) (billWeight t i.val) (stagePair b) a

theorem markedRowCheck_of_tiles (F : FittedLoad) (t : Fin 28) (hits : Fin 3 → ℕ → ℕ)
    (T W : Arrivals) (b : ℕ) (hb : 0 < b) (i : Fin 3) (v : ℕ → ℕ → ℕ) (a : ℕ)
    (tiles : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      markedPrefixTile t F.cuts F.first b i (T i b) (W i b) k x ≤ v k x)
    (paid : markedPrefixTotal t b i v a = true) :
    F.markedRowCheck t hits T W b i a = true := by
  let A := F.inputs t
  let fee := if b = 7 then F.first else
    FitMenu.pairedPass (Event.width i) b (t.val+1) (T i b) (W i b)
  have bound := prefixAmount_le_tiles (t.val+1) (A.ordinary i (b-1)) (A.wild i (b-1)) fee v tiles
  have num : (F.markedCharge t hits T W b i).1 ≤ tileTotal (t.val+1) v := by
    by_cases h : b = 7
    · subst b
      simpa only [markedCharge, if_neg (by decide : ¬ (7 : ℕ) = 0), if_pos rfl, ↓reduceIte, Nat.reduceSub, A, fee] using bound
    · simpa only [markedCharge, if_neg (Nat.ne_of_gt hb), if_neg h, FitMenu.pairedAmount, A, fee] using bound
  have den : (F.markedCharge t hits T W b i).2 =
      (if b = 7 then 2^(192+144) else 2^192 * advanceUnit (Event.width i) b (t.val+1) (H (t.val+1))) := by
    simp only [markedCharge, if_neg (Nat.ne_of_gt hb)]
    split <;> rfl
  simp only [markedRowCheck, markedPrefixTotal, rowOk, den, decide_eq_true_eq] at paid ⊢
  exact ⟨paid.1, (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ num))).trans paid.2⟩

#print axioms markedRowCheck_of_tiles
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

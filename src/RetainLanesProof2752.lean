import RetainLanes2752
import RetainPackedBridge2752
import RetainEnd2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

open Reentry.Partial Reentry.Partial.Flex
open PhysicalSum.ChainRim.Duty.LatePair.Joint
namespace Terminal
open WideFinal
open RetainPacked2752 (coldPack hotPack coeff)

private theorem both_le (f : Bool → ℕ) (z : ℕ) :
    RetainPacked2752.both f ≤ z ↔ ∀ i, f i ≤ z := by
  rw [RetainPacked2752.both, max_le_iff]
  constructor
  · rintro ⟨a,b⟩ (_|_)
    · exact a
    · exact b
  · exact fun h => ⟨h false,h true⟩

private theorem guarded_le (b : Bool) (n z : ℕ) :
    (if b then n else 0) ≤ z ↔ (b = true → n ≤ z) := by
  cases b <;> simp

private theorem two (P : (Fin 2 → Bool) → Prop) :
    (∀ f, P f) ↔ ∀ i j, P ![i,j] := by
  constructor
  · exact fun h i j => h _
  · intro h f
    have e : ![f 0,f 1] = f := by funext i; fin_cases i <;> rfl
    exact e ▸ h (f 0) (f 1)

private theorem four (P : (Fin 4 → Bool) → Prop) :
    (∀ f, P f) ↔ ∀ a b c e, P ![a,b,c,e] := by
  constructor
  · exact fun h a b c e => h _
  · intro h f
    have u : ![f 0,f 1,f 2,f 3] = f := by funext i; fin_cases i <;> rfl
    exact u ▸ h (f 0) (f 1) (f 2) (f 3)

private theorem flags (q : ℕ) (d : Fin 4) (w : Window) (i j a b c e : Bool) :
    RetainPacked2752.allowed q d (packedState w) i j a b c e = true ↔
      billFlag q d w 0 0 ![i,j,a,b,c,e] := by
  simp only [RetainPacked2752.allowed, RetainPacked2752.permits, decide_eq_true_eq]
  <;> rfl

private theorem by_upper {x y : ℕ} (h : ∀ z, x ≤ z ↔ y ≤ z) : x = y :=
  le_antisymm ((h y).mpr le_rfl) ((h x).mp le_rfl)

theorem cold_eq (q : ℕ) (d : Fin 4) (w : Window) (x y : ℕ) :
    RetainPacked2752.cold q d (packedState w) x y = coldRows q d w 0 0 x y := by
  apply by_upper
  intro z
  simp only [RetainPacked2752.cold, both_le, guarded_le]
  simp only [flags, coldRows, WideFinal.choices,
    Finset.sup_le_iff, mem_filter, mem_univ, true_and, four]
  <;> rfl

theorem hot_eq (q : ℕ) (d : Fin 4) (w : Window) (x y : ℕ) :
    RetainPacked2752.hot q d (packedState w) false x y = hotRows q d w 0 0 x y := by
  apply by_upper
  intro z
  simp only [RetainPacked2752.hot, both_le, guarded_le]
  simp only [flags, hotRows, WideFinal.choices,
    Finset.sup_le_iff, mem_filter, mem_univ, true_and, two]
  <;> rfl

theorem quiet_eq (q : ℕ) (d : Fin 4) (w : Window) (x y : ℕ) :
    RetainPacked2752.hot q d (packedState w) true x y = quietRows q d w 0 0 x y := by
  apply by_upper
  intro z
  simp only [RetainPacked2752.hot, both_le, guarded_le]
  simp only [flags, quietRows, WideFinal.choices,
    Finset.sup_le_iff, mem_filter, mem_univ, true_and, two]
  <;> rfl

end Terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752

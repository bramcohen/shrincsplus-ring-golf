import Uniform2752TerminalPairTrace

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths Paired Paired.Duty.RefinedGate
open Reentry.Partial Reentry.Partial.Flex
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.Duty
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Reuse.Later.Six
set_option autoImplicit false
set_option maxHeartbeats 1200000

abbrev FeeCache := List (ℕ × ℕ)

def fillFees (q : ℕ) (V : CountFee) : FeeCache :=
  (List.range (q+1)).map fun k => (V false k, V true k)

def readFees (L : FeeCache) : CountFee := fun h k =>
  let pair := L.getD k (0,0)
  if h then pair.2 else pair.1

def cacheStep (u b q : ℕ) (F : CountFee) : CountFee :=
  readFees (fillFees q (pairStep u b q F))

def cacheTrace (u q : ℕ) (F : CountFee) : Counter
  | 0 => F
  | m+1 => cacheStep u (6-m) q (cacheTrace u q F m)

private theorem read_fill (q : ℕ) (V : CountFee) (h : Bool) (k : ℕ) :
    readFees (fillFees q V) h k = if k ≤ q then V h k else 0 := by
  by_cases hk : k ≤ q
  · have lt : k < (fillFees q V).length := by simp only [fillFees, List.length_map, List.length_range]; omega
    simp only [readFees, List.getD, List.getElem?_eq_getElem lt, if_pos hk]
    cases h <;> simp [fillFees]
  · have ge : (fillFees q V).length ≤ k := by simp only [fillFees, List.length_map, List.length_range]; omega
    cases h <;> simp [readFees, List.getD, List.getElem?_eq_none ge, hk]

theorem cacheStep_eq (u b q : ℕ) (F : CountFee) :
    cacheStep u b q F = pairStep u b q F := by
  funext h k
  unfold cacheStep
  rw [read_fill]
  by_cases hk : k ≤ q
  · exact if_pos hk
  · simp [pairStep, hk]

theorem cacheTrace_eq (u q : ℕ) (F : CountFee) :
    cacheTrace u q F = pairTrace u q F := by
  funext m
  induction m with
  | zero => rfl
  | succ m ih => rw [cacheTrace, pairTrace, ih, cacheStep_eq]

theorem cache_width {t : Fin 28} {H : Thresholds} {i : Fin 3}
    {W : Counter} {P : Marked → ℕ} {v : Fin 8 → ℕ}
    (ok : TaggedOK.WidthBound t H i W P v) :
    TaggedOK.WidthBound t H i
      (cacheTrace (Event.width i) (t.val+1) (W 0)) P v := by
  rw [cacheTrace_eq]
  exact pair_width ok

#print axioms read_fill
#print axioms cacheStep_eq
#print axioms cacheTrace_eq
#print axioms cache_width

end Reuse.Later.Six
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

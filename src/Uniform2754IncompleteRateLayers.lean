import Uniform2754IncompletePrefixIntervalStart
import Uniform2754IncompletePrefixScalarTotal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem

def layerRate (u : Spot) (i : ℕ) : ℚ := 1 / (2:ℚ)^(min 11 (11+i-u.1))

def layerHits (L y : ℤ) (u : Spot) (i : ℕ) :=
  (Icc 0 (L*size i)).filter fun x => canFollow y u.2 u.1 (i,x)

theorem layerExcess (L y : ℤ) (u : Spot) (i : ℕ) {v : ℚ} (hv : 0 ≤ v) :
    (∑ x ∈ Icc 0 (L*size i), max (SheetMass.slotRate y u (i,x) - v) 0) =
      (layerHits L y u i).card * max (layerRate u i - v) 0 := by
  rw [←nsmul_eq_mul,←sum_const,layerHits,sum_filter]
  apply sum_congr rfl
  intro x _
  unfold SheetMass.slotRate following
  by_cases reach : canFollow y u.2 u.1 (i,x)
  · rw [if_pos reach,if_pos reach]
    rfl
  rw [if_neg reach,if_neg reach,zero_sub,max_eq_right (neg_nonpos.mpr hv)]

theorem slotSum (L : ℤ) (h : ℕ) (f : Spot → ℚ) :
    ∑ z ∈ slotsHere L h, f z =
    ∑ i ∈ range h, ∑ x ∈ Icc 0 (L*size i), f (i,x) := by
  rw [slotsHere,sum_biUnion]
  · apply sum_congr rfl
    intro i _
    rw [sum_image]
    exact fun x _ y _ e => (Prod.mk.inj e).2
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro z hi hj
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  obtain ⟨y,_,e⟩ := mem_image.mp hj
  exact ne (Prod.mk.inj e).1.symm

theorem ceilingByLayer (L y : ℤ) (h c : ℕ) (b : ℕ → Spot → ℚ) (u : Spot)
    (nn : 0 ≤ b c u) :
    Grouped.ceiling ⟨h,L,y,[]⟩ b c u =
      c * b c u + ∑ i ∈ range h, (layerHits L y u i).card * max (layerRate u i - b c u) 0 := by
  unfold Grouped.ceiling Grouped.excess
  rw [slotSum]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => layerExcess L y u i nn)

#print axioms ceilingByLayer
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

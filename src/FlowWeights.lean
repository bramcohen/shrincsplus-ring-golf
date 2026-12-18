import FlowKnot
import FlowScale
import TwinUnits
namespace Short2755.Primary.Trio.Track.Block.Flow
open Finset Grid.Join.CoverageSplit.RootPrice
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

variable (t : Fin 14) (q k r n : ℕ) (w : Kernel) (a : ℕ → ℤ)
def represents :=
  ∀ d : ℕ, w.edge t k r n d =
    (∑ i ∈ range 256, (a i:ℚ) * jump (locate (i/255:ℚ)) d) / normalizer t k r

theorem ordinaryBins (b : Bool) (h : k+r≤q)
    (valid : ∀ i<256, (a i:ℚ) = rawBins t b k r n i) :
    represents t k r n (pulseKernel q b) a := by
  intro d
  rw [binnedEdge _ _ _ _ _ _ _ h]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [valid i (mem_range.mp hi)]

theorem twinBins (b : Bool) (h : k+r≤q)
    (valid : ∀ i<256, (a i:ℚ) = Sibling.rawBins b t q k r n i) :
    represents t k r n (Sibling.pulseKernel q b) a := by
  intro d
  rw [Sibling.binnedEdge _ _ _ _ _ _ _ h]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [valid i (mem_range.mp hi)]

def denominator (m : ℕ) : ℤ :=
  weightBase m * ((255:ℤ)*2^(width 16 t))^(k+r)*1024^r

theorem denExact (m : ℕ) :
    (denominator t k r m : ℚ) = (weightBase m:ℚ) * normalizer t k r := by
  unfold denominator normalizer units
  push_cast
  ring

variable (e : ℕ → ℕ) (m : ℕ)
theorem clearEdge (hm : 52 ≤ m) (h : represents t k r n w a) (d : ℕ) :
    (amplified e w).edge t k r n d =
     ((2:ℚ)^(e t)*dot a m d) / (denominator t k r m:ℚ) := by
  have nz : (weightBase m:ℚ) ≠ 0 := by unfold weightBase; push_cast; positivity
  simp only [amplified,h d,dotExact _ _ _ hm,denExact]
  rw [←mul_div_assoc,mul_left_comm,mul_div_mul_left _ _ nz]

theorem clearSum (hm : 52 ≤ m) (h : represents t k r n w a) :
    (∑ d ∈ range 54, (amplified e w).edge t k r n d) =
    ((2:ℚ)^(e t) * ((∑ i ∈ range 256, a i * cents m i : ℤ):ℚ)) / (denominator t k r m:ℚ) := by
  simp_rw [clearEdge t k r n w a e m hm h]
  rw [←sum_div,←mul_sum,←Int.cast_sum,dotTotal _ _ hm]

#print axioms clearSum
end
end Short2755.Primary.Trio.Track.Block.Flow

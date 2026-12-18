import TwinSlots
namespace Short2755.Primary.Trio.Track.Sibling
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint (offset nextOffset)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

open Block
variable (seven : Bool) (t : Fin 14) (q : ℕ)
def rawCDF (k r n : ℕ) (v : Vec) (a : Signs) :=
  if Block.test v a 0 then poly
    (List.replicate k (Block.scaled (units t) (slotPair seven t v a .present)) ++
     List.replicate r (Block.scaled (units t*1024) (slotPair seven t v a .start)) ++
     List.replicate (q-k-r) (slotPair seven t v a .idle)) n else 0

theorem cdfUnits (k r n : ℕ) (v : Vec) (a : Signs) :
    rawCDF seven t q k r n v a = normalizer t k r * fastCDF seven t q k r n v a := by
  rw [rawCDF,fastCDF]
  split
  · let rest := List.replicate (q-k-r) (slotPair seven t v a .idle)
    have e (j : ℕ) := scalePoly (units t*1024) (slotPair seven t v a .start) rest rest 1
      (fun _ => (one_mul _).symm) r j
    simp only [mul_one] at e
    simp only [List.append_assoc]
    rw [scalePoly _ _ _ _ _ e,normalizer,pow_add,mul_pow,mul_assoc (units t ^ k) (units t ^ r)]
  · simp

theorem rawRecovery (k r n : ℕ) (v : Vec) :
    differenceAt (rawCDF seven t q k r n) v =
      normalizer t k r * differenceAt (fastCDF seven t q k r n) v := by
  rw [differenceAt,differenceAt,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [cdfUnits]
  ring

theorem normalizedEdge (k r n d : ℕ) (m : k+r≤q) :
    (pulseKernel q seven).edge t k r n d =
      (∑ v ∈ rowBox t, differenceAt (rawCDF seven t q k r n) v * effect t d v) /
        normalizer t k r := by
  simp only [pulseKernel,if_pos m,atFin,tableRow,fastExact]
  rw [eq_div_iff (show normalizer t k r ≠ 0 by
    unfold normalizer units;positivity),sum_mul]
  apply sum_congr rfl
  intro v _
  rw [rawRecovery];ring

variable (k r n : ℕ)
def rawBins := rankBuckets t (differenceAt (rawCDF seven t q k r n))
theorem binnedEdge (d : ℕ) (m : k+r≤q) :
    (pulseKernel q seven).edge t k r n d =
    (∑ i ∈ range 256, rawBins seven t q k r n i * jump (locate (i/255:ℚ)) d) / normalizer t k r := by
  rw [normalizedEdge _ _ _ _ _ _ _ m]
  exact congrArg (fun x => x / normalizer t k r)
    (regroupBins t _ (fun i => jump (locate (i/255:ℚ)) d))

theorem binnedTotal (m : k+r≤q) :
    (∑ d ∈ range 54, (pulseKernel q seven).edge t k r n d) =
      (∑ i ∈ range 256, rawBins seven t q k r n i * (i/255:ℚ)) / normalizer t k r := by
  simp_rw [binnedEdge seven t q k r n _ m]
  rw [←sum_div,sum_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [←mul_sum,jumpSum (Nat.le_of_lt_succ (mem_range.mp hi))]

#print axioms binnedTotal
end
end Short2755.Primary.Trio.Track.Sibling

import PulseSlots
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint (offset nextOffset)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000


def scaled (m : ℚ) (v : Rate) : Rate := (m*v.1,m*v.2)
theorem scalePoly (m : ℚ) (v : Rate) (a b : List Rate) (y : ℚ)
    (h : ∀ n, poly a n=y*poly b n) (k n : ℕ) :
    poly (List.replicate k (scaled m v) ++ a) n =
      m^k*y*poly (List.replicate k v ++ b) n := by
  induction k generalizing n with
  | zero => simp [h]
  | succ k ih =>
    simp only [List.replicate_succ,List.cons_append,poly,scaled,pow_succ] at ih ⊢
    rw [ih,ih]
    split <;> ring

variable (seven : Bool) (t : Fin 14)

def units (t : Fin 14) : ℚ := 255*2^(width 16 t)
def normalizer (k r : ℕ) : ℚ := units t^(k+r)*1024^r
def rawCDF (k r n : ℕ) (v : Vec) (a : Signs) :=
  if test v a 0 then poly
    (List.replicate k (scaled (units t) (slotPair seven t v a .present)) ++
     List.replicate r (scaled (units t*1024) (slotPair seven t v a .start))) n else 0

theorem cdfUnits (k r n : ℕ) (v : Vec) (a : Signs) :
    rawCDF seven t k r n v a = normalizer t k r * jointRows seven t k r n v a := by
  rw [rawCDF,jointRows]
  split
  · have e (j : ℕ) := scalePoly (units t*1024) (slotPair seven t v a .start) [] [] 1
      (fun _ => (one_mul _).symm) r j
    simp only [List.append_nil,mul_one] at e
    rw [scalePoly _ _ _ _ _ e,normalizer,pow_add,mul_pow,mul_assoc (units t ^ k) (units t ^ r)]
  · simp

theorem rawRecovery (k r n : ℕ) (v : Vec) :
    differenceAt (rawCDF seven t k r n) v =
      normalizer t k r * differenceAt (jointRows seven t k r n) v := by
  rw [differenceAt,differenceAt,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [cdfUnits]
  ring

theorem normalizedEdge (q k r n d : ℕ) (m : k+r≤q) :
    (pulseKernel q seven).edge t k r n d =
      (∑ v ∈ rowBox t, differenceAt (rawCDF seven t k r n) v * effect t d v) /
        normalizer t k r := by
  rw [edgeExact _ _ _ _ _ _ _ m,slotEdge,eq_div_iff (show normalizer t k r ≠ 0 by
    unfold normalizer units;positivity),sum_mul]
  apply sum_congr rfl
  intro v _
  rw [rawRecovery];ring

#print axioms normalizedEdge
end
end Short2755.Primary.Trio.Track.Block

import RootRouteAvgRest
import RootActiveCertFull
import RootAssembleLift
import RootCountExp
import RootFitsLayout
import RootSizeOwner
import RootSizeResidual

namespace Short2755.Primary.TrioCross
open Shared Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open Grid.Join.CoverageSplit.Ledger.Terminal.Rank
open _root_.Short2755.Primary.Grid.Join.Measure
open RootSize (interaction)
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 12000
variable {J : Type} [Fintype J] [DecidableEq J]
def pairs (f : J → J → ℚ) := ∑ p : J, ∑ q ∈ univ.erase p, f p q
theorem expand (g : J → ℚ) :
    interaction g = pairs (fun p q => g p * g q) / (4*d .equal) := by
  unfold interaction pairs
  rw [pow_two,sum_mul,←sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro p _
  rw [mul_sum,pow_two]
  exact sub_eq_of_eq_add (sum_erase_add _ (fun q => g p * g q) (mem_univ p)).symm

variable (i : Fin 31) (B : Fin (load i) → Rank.Path) (R : Matrix (load i))
def m (j : Fin 512) := Cert.exactMean (occupancy i B j)
def s (j : Fin 512) := RootSize.second (occupancy i B j)

theorem mom (j : Fin 512) : Rank.G i B j = m i B j := by
  unfold Rank.G m occupancy
  exact Cert.actual _ (Cert.countBound i _ j)

def kernel (j k : Fin 512) := if j = k then s i B j else m i B j * m i B k
theorem dominate (j k : Fin 512) : GG i B j k ≤ kernel i B j k := by
  unfold GG kernel
  by_cases h : j=k
  · rw [if_pos h,if_pos h]
    simpa only [s,occupancy,pow_two] using RootSize.bound _ (Cert.countBound i (affix B 0) j)
  rw [if_neg h,if_neg h,mom,mom]

variable (owner : J → Fin 512) (t : J → ℚ)
def part (a : Light.Guards i) (p : J) :=
  t p * gateFraction i (affix B R) a (owner p)

theorem fixedPair (p q : J) :
    umean (Light.Guards i) (fun a => part i B R owner t a p * part i B R owner t a q) =
    t p * t q * GG i B (owner p) (owner q) := by
  unfold part
  simp only [mul_mul_mul_comm (t p) _ (t q),umean_mul_left, Light.gatePair]

def bill (K : Fin 512 → Fin 512 → ℚ) :=
  pairs (fun p q => t p * t q * K (owner p) (owner q)) / (4*d .equal)

theorem exactCross :
    umean (Light.Guards i) (fun a => interaction (part i B R owner t a)) =
    bill owner t (GG i B) := by
  simp only [expand,pairs,div_eq_mul_inv,umean_mul_right,umean_sum,fixedPair,bill]

theorem billed (nn : ∀ p, 0 ≤ t p) :
    umean (Light.Guards i) (fun a => interaction (part i B R owner t a)) ≤
    bill owner t (kernel i B) := by
  have hd := (repricing .equal).1
  rw [exactCross]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun p _ => sum_le_sum fun q _ =>
    mul_le_mul_of_nonneg_left (dominate i B _ _) (mul_nonneg (nn p) (nn q))

#print axioms billed
end
end Short2755.Primary.TrioCross

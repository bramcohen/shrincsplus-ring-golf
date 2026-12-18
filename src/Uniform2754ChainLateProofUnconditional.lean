import Uniform2754ChainLateProofCoarse
import Uniform2754HighSourceEnvelope
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

def raw (k : Fin 3) (n i d : ℕ) := 2 * (n.descFactorial d * perMarker k i^d : ℚ)

theorem rawNN (k : Fin 3) (n i d : ℕ) : 0 ≤ raw k n i d := by
  have g : 0 ≤ degreeScale k.val (i+1) := le_trans (by norm_num : (0:ℚ)≤1) (le_max_left ..)
  unfold raw perMarker
  positivity

theorem fallback (k : Fin 3) {n i h : ℕ} (hn : 0<n) (hi : i<44) (bound : n ≤ 28)
    (lo : 2 ≤ h) (hh : h≤11) (last : i+h ≤ 46) (c : Fin 9) :
    occurrenceCost (completeClass i h hh c) k n ≤
    projectedBill n i h c (fun d => Load.unitCap k * raw k n i d) := by
  refine price bound (by omega) lo hh last c (fun _ => univ)
    (fun x => coarse k x i hn hi) (fun x => coarseCover k x i hn hi) _ ?_
    (fun d _ => mul_nonneg (Load.capPos _) (rawNN _ _ _ _))
  intro d _
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  refine le_trans (b:=avg (fun _ : Ticket => raw k n i d)) (avgMono ?_) (avgConst _).le
  intro x
  refine (collapse k x i hn hi d).trans ?_
  rw [raw]
  have sm : 0 ≤ singleMass k x i := sum_nonneg fun _ _ => probNN _
  have g : 0 ≤ degreeScale k.val (i+1) := le_trans (by norm_num : (0:ℚ)≤1) (le_max_left ..)
  have mm : 0 ≤ singleMarked k x i := by
    apply sum_nonneg
    intro m _
    apply mul_nonneg (probNN _)
    unfold singleFee multiplier
    split_ifs <;> positivity
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine mul_le_mul ?_ (pow_le_pow_left₀ mm (totalMarked k x i hi) _) (pow_nonneg mm _) (by positivity)
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ sm (totalMass k x i))
#print axioms fallback
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full

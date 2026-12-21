import Uniform2754IncompleteSeedClear
import Uniform2754IncompletePackedCuts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
open Finset Contacts Terminal Reentry.Partial
open _root_.Uniform2754.IncompleteEndFold
open _root_.Alias29.FastEnd (layouts ways)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
open _root_.Uniform2754.IncompleteLaw (spec32)

open Cover PhysicalRanks Paths EndWord
open _root_.Uniform2754.IncompleteLaw

def freq (x : Tuple4) (m : ℕ) : ℚ≥0 :=
  (∑ k ∈ range spec32.count, if cmpMask x (spec32.word k) = m then
    (uniformWt spec32.r spec32.count k : ℚ≥0) else 0) / spec32.r

theorem freq_eq (x : Tuple4) (m : ℕ) :
    (freq x m : ℚ) =
    avg (fun y : Fin spec32.r => Masks.ind (cmpMask x (unpack lastCode y.val) = m)) := by
  rw [lastMatches.mean (fun w => Masks.ind (cmpMask x w = m))]
  simp only [freq,NNRat.cast_div,NNRat.cast_natCast,NNRat.cast_sum,sum_div]
  apply sum_congr rfl
  intro i _
  unfold Masks.ind
  split_ifs <;> simp [Spec.fee]

theorem freq_avg (x : Tuple4) (F : ℕ → ℚ) :
    (∑ m ∈ range 16, (freq x m : ℚ) * F m) =
    avg (fun y : Fin spec32.r => F (cmpMask x (unpack lastCode y.val))) := by
  simp only [freq_eq,avg,div_mul_eq_mul_div,sum_mul,←sum_div]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro y _
  simp [Masks.ind,ite_mul,cmpMask_lt]

theorem freq_one (x : Tuple4) : ∑ m ∈ range 16, freq x m = 1 := by
  apply NNRat.coe_injective
  rw [NNRat.cast_sum,NNRat.cast_one]
  have e := freq_avg x (fun _ => 1)
  simpa [avg,show spec32.r = 2025 by rfl] using e

#print axioms freq_one
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed

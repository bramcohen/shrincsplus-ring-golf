import Uniform2754IncompleteSeedFreq
import Uniform2754IncompleteSeedRun
import Alias29PinAllScaled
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
open _root_.Uniform2754.IncompleteWord (liveLen)

theorem spent_bits (r : Run) (hr : r.valid) : ((2 : ℚ)⁻¹) ^ spent r = halfBits8 r := by
  have e : spent r = min r.finalBit8 4 - min r.first8 4 := by
    cases r <;> simp only [Run.valid,spent,liveLen,Run.finalBit8,Run.first8] at * <;>
      (try split_ifs) <;> omega
  rw [halfBits8,e,inv_pow,one_div]

theorem kept_avg (x : Tuple4) (S : ℕ) (r : Run) (hr : r.valid) :
    (kept (freq x) S r : ℚ) = halfBits8 r * avg (fun y : Fin spec32.r =>
      Masks.ind (selects (tableMask r (cmpMask x (unpack lastCode y.val))) (bits S))) := by
  rw [←freq_avg x (fun m => Masks.ind (selects (tableMask r m) (bits S))),mul_sum,
    kept,NNRat.cast_sum]
  apply sum_congr rfl
  intro m _
  by_cases h : selects (tableMask r m) (bits S)
  · rw [if_pos h,NNRat.cast_mul,NNRat.cast_pow,NNRat.cast_inv,NNRat.cast_ofNat,spent_bits r hr]
    simp [Masks.ind,h,mul_comm]
  simp [Masks.ind,h]

theorem kept_rate (t : Fin 11) (ht : t = 9 ∨ t = 10) (x : Fin spec32.r) (S : ℕ)
    (r : Run) (hr : r.valid) :
    (kept (freq (unpack lastCode x.val)) S r : ℚ) =
      rate4 t.val (Fin.cast (show spec32.r = radix t.val by rcases ht with rfl|rfl <;> rfl) x)
        (bits S) r := by
  rw [kept_avg _ _ _ hr,rateEq4,ratioEq4 _ _ hr]
  simp only [clear_mask _ _ hr]
  rcases ht with rfl | rfl <;> rfl

#print axioms kept_rate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed

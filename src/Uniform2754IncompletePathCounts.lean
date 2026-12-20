import Uniform2754IncompletePathHistogram
import Uniform2754IncompletePathRates
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.PathBill
open Finset Paths
open _root_.Alias29.Alphabet
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

open _root_.Uniform2754.IncompleteHistogram

theorem total_eq (f : ℕ → ℕ) (n : ℕ) : _root_.Uniform2754.IncompleteHistogram.total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [_root_.Uniform2754.IncompleteHistogram.total]
  | succ n ih =>
    unfold _root_.Uniform2754.IncompleteHistogram.total at *
    rw [List.range_succ,List.map_append,List.sum_append,sum_range_succ,ih]
    simp

theorem massCount (i : ℕ) (b : Fin 11) (j : Fin 16) :
    digitMass (letter i b) j =
      (_root_.Uniform2754.IncompleteHistogram.total (_root_.Uniform2754.IncompleteHistogram.hits (Paths.lookup b.val) i j.val) (Paths.radix b.val) : ℚ) / Paths.radix b.val := by
  unfold digitMass avg
  rw [Fintype.card_fin,total_eq,←Fin.sum_univ_eq_sum_range]
  push_cast
  congr 1
  apply sum_congr rfl
  intro x _
  simp [Contacts.Masks.ind,Fin.ext_iff,letter,digitAt,_root_.Uniform2754.IncompleteHistogram.hits]

theorem freqCount (i : ℕ) (b : Fin 11) :
    frequencyFee i b =
      ((Paths.radix b.val : ℚ)^2 + squares (Paths.lookup b.val) i (Paths.radix b.val)) /
        (2 * (Paths.radix b.val : ℚ)^2) := by
  unfold frequencyFee squares
  simp_rw [massCount,div_pow]
  rw [←sum_div,total_eq,←Fin.sum_univ_eq_sum_range]
  push_cast
  have h : (0:ℚ) < Paths.radix b.val := by exact_mod_cast (Paths.limits b.val).1
  field_simp

#print axioms freqCount
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.PathBill

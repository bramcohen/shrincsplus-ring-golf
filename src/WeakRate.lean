import WeakMean
import RootFundRetry
namespace Short2755.Primary.RootGame.CellChoice.Build.Weak
open Windows RateAudit Finset FitsCert Distinct HighTail
open _root_.Short2755.Primary.Grid.Join.Measure
open KeyTail
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
open ShrincsGolfCandidate.CodeW Grid.Join.CoverageSplit
open scoped ENNReal
open AllRows
variable (a : Failures) (h : usable a)
def Nmax : ℕ := 2^40+71761947897
theorem monotoneMean : Monotone (mean a h) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold mean Law.ev
  apply sum_le_sum
  intro j _
  have hp := (masked a h).pos j
  have up : (masked a h).wt j ≤ 1 := by
    by_cases mem : j ∈ surviving a
    · exact (weights a h j mem).2.2.1.trans (by decide +kernel)
    · rw [show (masked a h).wt j = 0 from if_neg mem]; norm_num
  apply mul_le_mul_of_nonneg_left _ hp
  have m := PrefixMean.rises hp up (PrefixMean.increasing (cls j)) n 0
  dsimp only
  rw [single]
  unfold fee
  linarith only [mul_le_mul_of_nonneg_left m hp]

theorem unmasked {v u : ℚ} (hv : 1 ≤ v) (hu : 0 ≤ u) (test : PrefixMean.endpoints v u)
    (hm : envelope (fun _ => 0) ≤ 1) :
    PrefixMean.average clean Nmax ≤ 1/2/scale := by
  have hw : tightO ∈ tightTable := by simp [tightTable]
  have m := (le_add_of_nonneg_right (by norm_num : (0:ℚ) ≤ 0)).trans
    (means (fun _ => 0) hm tightO hw)
  exact PrefixMean.completeEndpoints oneKey (fun _ => clean) tightO hw m hv hu test ()

def cap := ratio^94 * (1/2/scale) + tail
theorem price {n : ℕ} (hn : n ≤ Nmax) (base : PrefixMean.average clean Nmax ≤ 1/2/scale) :
    mean a h n ≤ cap :=
  ((monotoneMean a h hn).trans (compare a h Nmax le_rfl)).trans
    (add_le_add (mul_le_mul_of_nonneg_left base (by exact pow_nonneg (zero_le_one.trans ratioOne) _)) le_rfl)

theorem numeric : Alt131.c + Alt131.acc * cap ≤ 28637/10000/2^127 := by decide +kernel

theorem room (q : ℕ) : (q:ℚ) * (495/100/2^127) ≤ 5 * allowanceAt q := by
  have h : (q:ℚ)*(99/100/2^127) ≤ allowanceAt q := by
    unfold allowanceAt
    split
    next h => exact (Prefix.ceilingIff q _).mpr (loadShort q h)
    next => exact le_rfl
  linarith only [h]

theorem linear {n : ℕ} (hn : n ≤ Nmax) (base : PrefixMean.average clean Nmax ≤ 1/2/scale)
    (q : ℕ) :
    q * (Alt131.c + Alt131.acc * mean a h n) + q*(20863/10000/2^127) ≤ 5 * allowanceAt q := by
  have t := (add_le_add (le_refl Alt131.c) (mul_le_mul_of_nonneg_left (price a h hn base)
    (by decide +kernel : 0 ≤ Alt131.acc))).trans numeric
  linarith only [room q,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg q)]

theorem tape {I : Type} [Fintype I] (t : Tape I) (q n : ℕ) (hn : n ≤ Nmax)
    (base : PrefixMean.average clean Nmax ≤ 1/2/scale)
    (mx : t.ev t.mx ≤ Alt131.c + Alt131.acc * mean a h n)
    (p : ℝ≥0∞) (hp : p ≤ ENNReal.ofReal ((t.cost q + q*(20863/10000/2^127):ℚ):ℝ)) :
    p ≤ ENNReal.ofReal ((5*allowanceAt q:ℚ):ℝ) := by
  apply hp.trans
  apply ENNReal.ofReal_le_ofReal
  apply (Rat.cast_le (K:=ℝ)).mpr
  exact (add_le_add ((t.weak q).trans (mul_le_mul_of_nonneg_left mx (Nat.cast_nonneg q))) le_rfl).trans
    (linear a h hn base q)
#print axioms unmasked
#print axioms tape
end
end Short2755.Primary.RootGame.CellChoice.Build.Weak
-- probe orig032 1231

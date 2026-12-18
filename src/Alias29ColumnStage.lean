import Alias29ColumnGame
namespace Short2755.Primary.RootGame.Alias29.External.Stopped
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

def leafRate : ℚ := 1/(131*2^119)+1/2^183
def rootRate : ℚ := Column.rho / Fintype.card Column.Root
theorem rootPrice (y : Column.Root) :
    ((Column.pre Column.reduce y).card:ℚ) / Fintype.card _root_.Alias29.Shortage.Ans ≤ rootRate :=
  Column.rootBound y
theorem stageRates :
    (1-Alt131.c)^2 ≤ 1-leafRate ∧ (1-Alt131.c)^3 ≤ 1-rootRate ∧
    0 ≤ 1-Alt131.c ∧ 0 ≤ Alt131.c := by
  unfold rootRate Column.Root
  rw [Fintype.card_fin]
  decide +kernel

/-- With disjoint paid groups, each chain of length two or three can be
accounted for as individual public slots on the completed trace. -/
theorem survival {x : ℚ} (lo : Alt131.c ≤ x) (hi : x ≤ 1)
    (a b m n : ℕ) (enough : 2*a+3*b+m ≤ n) :
    (1-x)^n ≤ (1-leafRate)^a * (1-rootRate)^b * (1-x)^m := by
  have p := sub_nonneg.mpr hi
  have le : 1-x ≤ 1-Alt131.c := by linarith
  refine le_trans (pow_le_pow_of_le_one p (by linarith [stageRates.2.2.2]) enough) ?_
  rw [pow_add,pow_add,pow_mul,pow_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (pow_le_pow_left₀ (sq_nonneg _) ((pow_le_pow_left₀ p le 2).trans stageRates.1) a)
    (pow_le_pow_left₀ (pow_nonneg p 3) ((pow_le_pow_left₀ p le 3).trans stageRates.2.1) b)
    (by positivity) (pow_nonneg ((sq_nonneg _).trans stageRates.1) _)) (pow_nonneg p _)

def disorder (Q : ℕ) : ℚ :=
  Q*(1/2^256 + leafRate*Q/2^256 + rootRate*(Q+1)/2^256)
def otherExtras (Q : ℕ) := disorder Q + Q*(1/2^330) + 1/2^144 + 1/2^400

def extras (Q : ℕ) := otherExtras Q + 1/2^132

theorem budget (Q : ℕ) (hi : Q ≤ 2^127) :
    extras Q ≤ 2791/1000/2^128 := by
  have hr : 0 ≤ rootRate := by unfold rootRate Column.Root;rw [Fintype.card_fin]; decide +kernel
  have hl : 0 ≤ leafRate := by unfold leafRate; positivity
  have q : (Q:ℚ) ≤ 2^127 := by exact_mod_cast hi
  refine le_trans (b:=extras (2^127)) ?_ ?_
  · unfold extras otherExtras disorder
    push_cast
    gcongr <;> exact_mod_cast hi
  · unfold extras otherExtras disorder rootRate Column.Root
    rw [Fintype.card_fin]
    decide +kernel

theorem finalCost (Q : ℕ) (low : 2 ≤ Q) (hi : Q ≤ 2^127) :
    ((Q-2:ℕ):ℚ)*(1/2^127) + extras Q ≤ Q*(1/2^127) := by
  rw [Nat.cast_sub low,Nat.cast_ofNat]
  linarith only [budget Q hi]

theorem includeExceptions (Q : ℕ) (low : 2 ≤ Q) (hi : Q ≤ 2^127)
    {actual main : ℝ≥0∞}
    (bound : main ≤ ENNReal.ofReal (((((Q-2:ℕ):ℚ)*(1/2^127)):ℚ):ℝ))
    (transfer : actual ≤ main + ENNReal.ofReal (extras Q:ℝ)) :
    actual ≤ ENNReal.ofReal ((Q*(1/2^127):ℚ):ℝ) := by
  refine transfer.trans ((add_le_add bound le_rfl).trans ?_)
  have hr : 0 ≤ rootRate := by unfold rootRate Column.Root;rw [Fintype.card_fin]; decide +kernel
  have h : 0 ≤ extras Q := by unfold extras otherExtras disorder leafRate; positivity
  rw [←ENNReal.ofReal_add (Rat.cast_nonneg.mpr (by positivity)) (Rat.cast_nonneg.mpr h),←Rat.cast_add]
  exact ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr (finalCost Q low hi))
#print axioms includeExceptions
#print axioms survival
end
end Short2755.Primary.RootGame.Alias29.External.Stopped

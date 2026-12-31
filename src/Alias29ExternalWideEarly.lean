import Alias29ExternalWideFlags
namespace Short2755.Primary.RootGame.Alias29.External.Wide
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
open ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.Digest (Answer)
open CellChoice.Build
variable (a : SetData) {Msg : Type} [DecidableEq Msg] (u : Key) (adv : Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "U" => sample (game a u) adv q (2^40) w
open Coverage Credit Shared Grid.Join.CoverageSplit
local notation "C" => tapeCount (2^26) (pass a u.t) (dist a u.t) u.oth adv q (2^40) w.cap

theorem fee (hw : w ∈ tightTable) :
    1/2^367 + 2*(w.cap:ℚ)*(2/Grid.Join.Measure.scale) ≤ (max w.lo (2^48):ℕ)*(1/10/2^127:ℚ) := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem smaller : Weak.cap ≤ 2/Grid.Join.Measure.scale := by decide +kernel

theorem reg [Fintype Msg] (hw : w ∈ tightTable) (lo : w.lo ≤ q) (big : 2^48 ≤ q) (hi : q ≤ w.hi)
    (base : Base) : (U).law.ev (early a u adv q w) ≤ q*(1/10/2^127) := by
  let v : ℚ := 1/2^w.k
  let flag := marked a u adv q w
  have hv : 0 ≤ v := by unfold v; positivity
  have pt (i : (U).I) : early a u adv q w i ≤
      (1+v)^((C).n i)/(1+v)^(w.cap+1) + 2*PrefixMean.marks flag w.cap i := by
    unfold early leave
    split
    next h =>
      apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (PrefixMean.markPos _ _ _))
      rw [le_div_iff₀ (by positivity),one_mul]
      exact pow_le_pow_right₀ (by linarith) (show w.cap+1 ≤ (C).n i from h)
    next h => exact le_add_of_nonneg_of_le (by positivity) (PrefixMean.markPaid C flag _ i (le_of_not_gt h))
  apply (RootGame.mono _ pt).trans
  rw [RootGame.add,RootGame.div,RootGame.mul]
  refine le_trans ?_ ((fee w hw).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (max_le lo big)) (by positivity)))
  refine add_le_add ((div_le_div_of_nonneg_right ((C).gen hv) (by positivity)).trans
    (tailBound (checked .equal w hw) hi)) ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (all_marks a u adv q w w.cap le_rfl).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have := (PrefixMean.numeric w hw).1
  exact (monotoneMean a (show min q (2^40)+w.cap ≤ Weak.Nmax by unfold Weak.Nmax;omega)).trans
    ((atMax a base).trans smaller)

theorem earlyShort [Fintype Msg] (base : Base) (low : 1 ≤ q) (hi : q ≤ 2^48) (hw : w.cap = 8) :
    (U).law.ev (early a u adv q w) ≤ q*(1/10/2^127) := by
  have cq : (1:ℚ) ≤ q := by exact_mod_cast low
  have bound : (min q (2^40)+8:ℕ) ≤ 9*q := by omega
  have e := (thin a (min q (2^40)+8) Weak.Nmax (by unfold Weak.Nmax;omega) le_rfl).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr bound) (by positivity))
      ((atMax a base).trans smaller) (avg_nn a u.t _) (by positivity))
  rw [Nat.cast_mul,Nat.cast_ofNat] at e
  have f : mean a (min q (2^40)+8) ≤ q * (9 * 17 * (2/Grid.Join.Measure.scale) / Weak.Nmax) := by
    rw [←mul_div_assoc,le_div_iff₀ (by decide +kernel : (0:ℚ)<Weak.Nmax)]
    linarith only [e]
  have c : 16 * (9 * 17 * (2/Grid.Join.Measure.scale) / Weak.Nmax) + 1/2^344 ≤ (1/10/2^127:ℚ) :=
    by decide +kernel
  exact (short a u adv q w hw hi).trans (by
    linarith only [f,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg q),cq])
#print axioms reg
#print axioms earlyShort
end
end Short2755.Primary.RootGame.Alias29.External.Wide

-- rss41004

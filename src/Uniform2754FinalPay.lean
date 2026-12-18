import Uniform2754FinalFlags
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct
variable (a : SetData) {Msg : Type} [DecidableEq Msg] (u : Input) (adv : Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "U" => sample (game a u) adv q (2^40) w
open Coverage Credit Shared Grid.Join.CoverageSplit
local notation "C" => tapeCount (2^26) (pass a u.t) (dist a u.t) u.oth adv q (2^40) w.cap

open Final2754

theorem reg [Fintype Msg] (hw : w ∈ tightTable) (big : 2^48 < q) (hi : q ≤ w.hi) :
    (U).law.ev (early a u adv q w) ≤ earlyCharge a q w := by
  rw [earlyCharge, if_neg (by omega)]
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

  refine add_le_add ((div_le_div_of_nonneg_right ((C).gen hv) (by positivity)).trans
    (tailBound (checked .equal w hw) hi)) ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact all_marks a u adv q w w.cap le_rfl
theorem fresh (xs : List Answer) :
    price (game a u) xs ≤ Alt131.c + Draw2754.acceptance * density a xs := by
  have e : chance (dist a u.t) (event xs) = density a xs := by
    obtain ⟨lo,_,eq⟩ := chance_ok (dist a u.t) (event xs)
    exact Rat.cast_injective (α:=ℝ) ((ENNReal.ofReal_eq_ofReal_iff
      (Rat.cast_nonneg.mpr lo) (Rat.cast_nonneg.mpr (dens_nn a xs))).mp
        (eq.trans (cov_now a u xs)))
  change max Alt131.c (chance (pass a u.t) (· = true)*chance (dist a u.t) (event xs)) ≤ _
  rw [pass_prob,e]
  exact max_le (le_add_of_nonneg_right (mul_nonneg (by decide +kernel) (dens_nn _ _)))
    (le_add_of_nonneg_of_le (by decide +kernel) (mul_le_mul_of_nonneg_right (freq_hi a) (dens_nn _ _)))

variable [Fintype Msg]

def cost := q * (Alt131.c + Draw2754.acceptance * mean a (2^40+w.cap)) + earlyCharge a q w
theorem price_main (he : (U).law.ev (early a u adv q w) ≤ earlyCharge a q w) :
    Pr[detBad event | detGame (config (game a u)) adv q (2^40)] ≤
      ENNReal.ofReal (cost a q w : ℝ) := by
  refine (pay (game a u) adv q (2^40) w).trans (ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr ?_))
  refine (RootGame.mono _ (g:=fun i =>
    q * (Alt131.c + Draw2754.acceptance * density a (history a u adv q w i)) + early a u adv q w i) ?_).trans ?_
  · intro i
    let z := history a u adv q w i
    obtain ⟨l,b,_⟩ := rates (game a u) z
    exact add_le_add ((PrefixMean.bounds ((by decide +kernel : 0 ≤ floorQ).trans l) b q).2.1.trans
      (mul_le_mul_of_nonneg_left (fresh a u z) (Nat.cast_nonneg q))) le_rfl
  rw [RootGame.add,RootGame.mul,RootGame.add,RootGame.const,RootGame.mul,density_mean]
  exact add_le_add le_rfl he

theorem choose (hi : q ≤ 2^127) :
    ∃ w, (q > 2^48 → w ∈ tightTable ∧ w.lo ≤ q) ∧ 2^40+w.cap ≤ Weak.Nmax ∧
      Pr[detBad event | detGame (config (game a u)) adv q (2^40)] ≤
        ENNReal.ofReal (cost a q w : ℝ) := by
  by_cases small : q ≤ 2^48
  · refine ⟨Sm.w, fun h => by omega, by decide +kernel, price_main _ _ _ _ _ ?_⟩
    rw [earlyCharge,if_pos small]
    exact short _ _ _ _ _ rfl small
  obtain ⟨z,hz,l,h⟩ := tightCovered q (by omega) hi
  have := (PrefixMean.numeric z hz).1
  exact ⟨z,fun _ => ⟨hz,l⟩,by unfold Weak.Nmax; omega,
    price_main _ _ _ _ _ (reg _ _ _ _ _ hz (by omega) h)⟩
#print axioms choose
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754

import Alias29ExternalWideEarly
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
theorem fresh (xs : List Answer) :
    price (game a u) xs ≤ Alt131.c + Alt131.acc * density a xs := by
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
theorem price_main (base : Base) (hw : 2^40+w.cap ≤ Weak.Nmax)
    (he : (U).law.ev (early a u adv q w) ≤ q*(1/10/2^127)) :
    Pr[detBad event | detGame (config (game a u)) adv q (2^40)] ≤
      ENNReal.ofReal ((2999/1000 * allowanceAt q : ℚ):ℝ) := by
  refine (pay (game a u) adv q (2^40) w).trans (ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr ?_))
  refine (RootGame.mono _ (g:=fun i =>
    q * (Alt131.c + Alt131.acc * density a (history a u adv q w i)) + early a u adv q w i) ?_).trans ?_
  · intro i
    let z := history a u adv q w i
    obtain ⟨l,b,_⟩ := rates (game a u) z
    exact add_le_add ((PrefixMean.bounds ((by decide +kernel : 0 ≤ floorQ).trans l) b q).2.1.trans
      (mul_le_mul_of_nonneg_left (fresh a u z) (Nat.cast_nonneg q))) le_rfl
  rw [RootGame.add,RootGame.mul,RootGame.add,RootGame.const,RootGame.mul,density_mean]
  refine (add_le_add (mul_le_mul_of_nonneg_left (numeric a base _ hw) (Nat.cast_nonneg q)) he).trans ?_
  linarith only [Weak.room q,Nat.cast_nonneg (α:=ℚ) q]

theorem uniformBound (base : Base) (low : 1 ≤ q) (hi : q ≤ 2^127) :
    Pr[detBad event | detGame (config (game a u)) adv q (2^40)] ≤
      ENNReal.ofReal ((2999/1000 * allowanceAt q : ℚ):ℝ) := by
  by_cases small : q ≤ 2^48
  · exact price_main a u adv q Sm.w base (by decide +kernel) (earlyShort a u adv q Sm.w base low small rfl)
  obtain ⟨z,hz,l,h⟩ := tightCovered q (by omega) hi
  have := (PrefixMean.numeric z hz).1
  exact price_main a u adv q z base (by unfold Weak.Nmax;omega)
    (reg a u adv q z hz l (by omega) h base)
#print axioms Wide.uniformBound
end
end Short2755.Primary.RootGame.Alias29.External.Wide

-- rss41004

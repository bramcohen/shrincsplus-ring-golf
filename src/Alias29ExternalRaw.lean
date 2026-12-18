import Alias29ExternalFlags
namespace Short2755.Primary.RootGame.Alias29.External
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
variable {Msg : Type} [DecidableEq Msg] (u : Key) (adv : Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "U" => sample u.model.game adv q (2^40) w
def history (i : (U).I) := ((U).out i).1 ++ ((U).out i).2.1
def mass (i : (U).I) := ∑ j, score u (history u adv q w i) j

theorem odds_lo : Alt131.acc/2 ≤ odds u.m := by
  unfold odds
  simp only [Ticket,_root_.Alias29.Digest.Route,Ranks,Fintype.card_prod,Fintype.card_fin]
  refine le_trans (b:=(((29*2826571050756:ℕ):ℚ)*copies*
      (((64*(2^46))*(255^15):ℕ):ℚ)/2^256)) (by decide +kernel) ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u.m.minimum) (by positivity)) (by positivity))
    (by positivity)

theorem mass_eq (i : (U).I) :
    mass u adv q w i = odds u.m*density u (history u adv q w i) := by
  unfold mass score density Law.ev atPlace
  rw [mul_sum]
  simp only [mul_assoc]

theorem density_mean [Fintype Msg] :
    (U).law.ev (fun i => density u (history u adv q w i)) = average u (2^40+w.cap) := by
  have e := blindTapeLaw (2^26) (pass u.m u.t) (dist u.m u.t) u.oth adv q (2^40) w.cap
    (density u) (dens_nn u)
  have cm := cov_mean u (2^40+w.cap)
  rw [ev_congr_S (sampleList_append (dist u.m u.t) (2^40) w.cap).symm,
    funext (cov_now u)] at cm
  simp only [expectedValue_bind,expectedValue_pure] at cm
  have nn : 0 ≤ (U).law.ev (fun i => density u (history u adv q w i)) :=
    sum_nonneg fun i _ => mul_nonneg ((U).law.pos i) (dens_nn _ _)
  exact Rat.cast_injective (α:=ℝ) ((ENNReal.ofReal_eq_ofReal_iff
    (Rat.cast_nonneg.mpr nn) (Rat.cast_nonneg.mpr (avg_nn u _))).mp (e.trans cm))

theorem mass_mean [Fintype Msg] :
    Alt131.acc/2*average u (2^40+w.cap) ≤ (U).law.ev (mass u adv q w) := by
  rw [funext (mass_eq u adv q w),RootGame.mul,density_mean]
  exact mul_le_mul_of_nonneg_right (odds_lo _) (avg_nn _ _)

open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
theorem allowance (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    (r*40000/10^6 + ceiling r)/2^127 + Cap.F w ≤ (Alt131.acc/2)*(1/2/scale) := by
  simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
#print axioms allowance
#print axioms mass_mean
end
end Short2755.Primary.RootGame.Alias29.External

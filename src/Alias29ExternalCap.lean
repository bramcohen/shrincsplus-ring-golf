import Alias29ExternalSmall
namespace Short2755.Primary.RootGame.Alias29.External.Sm
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
variable {Msg : Type} [DecidableEq Msg] (u : Key) (adv : Adv Salt Msg Answer) (q L : ℕ)
local notation "U" => sample u.model.game adv q q w

theorem shortRaw [Fintype Msg] (h : q ≤ 380688) :
    (U).law.ev (onTape u.model.game adv q q w) ≤
      q * Alt131.c + 20 * average u (q+8)+1/2^344 := by
  let f := fun (i : (U).I) => density u (tracks u adv q i)
  let g := fun (i : (U).I) => leave event q 8 ((U).out i).1
    ((U).out i).2.1 ((U).out i).2.2.core.early.length
  refine (RootGame.mono _ (g:=fun i => q*Alt131.c + 4*f i + g i) ?_).trans ?_
  · intro i
    let t := tracks u adv q i
    obtain ⟨l,b,_⟩ := rates u.model.game t
    refine add_le_add (show 1-(1-price u.model.game t)^q ≤ q*Alt131.c + 4*f i from ?_) (le_refl (g i))
    have z : (q:ℚ)*Alt131.acc ≤ 4 := by
      have h' : (q:ℚ) ≤ 380688 := by exact_mod_cast h
      exact (mul_le_mul_of_nonneg_right h' (by decide +kernel : 0 ≤ Alt131.acc)).trans
        (by decide +kernel)
    have pos := dens_nn u t
    have v : price u.model.game t ≤ Alt131.c + Alt131.acc * density u t := by
      rw [fresh]
      refine max_le (le_add_of_nonneg_right (mul_nonneg (by decide +kernel) pos)) ?_
      refine le_add_of_nonneg_of_le (by decide +kernel) ?_
      have e : ∑ j, score u t j = odds u.m * density u t := by
        unfold score density Law.ev atPlace
        rw [mul_sum]
        simp only [mul_assoc]
      exact e.le.trans (mul_le_mul_of_nonneg_right (odds_hi _) pos)
    apply (PrefixMean.bounds ((by decide +kernel : 0 ≤ floorQ).trans l) b q).2.1.trans
    apply (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg q)).trans
    rw [mul_add,←mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right z pos)
  rw [RootGame.add,RootGame.add,RootGame.const,RootGame.mul]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (dens_mean u adv q).le (by norm_num))) (leavePay u adv q h)).trans_eq ?_
  rw [show w.cap = 8 from rfl]
  ring

variable {K : Type} [Fintype K] [Fintype Msg] (ν : Law K) (keys : K → Key) (policy : K → Adv Salt Msg Answer)
local notation "G" => (fun k => Model.game (Key.model (keys k)))
def avg (n : ℕ) := ν.ev (fun k => average (keys k) n)
theorem capRisk (h : q ≤ 380688) :
    risk ν G policy q (2^40) ≤ ENNReal.ofReal ((q * Alt131.c + 20 * avg ν keys (q+8)+1/2^344:ℚ):ℝ) := by
  have c : risk ν G policy q (2^40) = risk ν G policy q q := by
    apply sum_congr rfl
    intro k _
    rw [capped (policy k) q (2^40) _ (by omega)]
  rw [c]
  refine (risk_le ν G policy q q w).trans (ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr ?_))
  rw [bill,law,jointLaw.ev]
  refine (RootGame.mono ν (fun k => shortRaw (keys k) (policy k) q h)).trans_eq ?_
  rw [RootGame.add,RootGame.add,RootGame.const,RootGame.mul,RootGame.const]
  rfl
#print axioms capRisk
end
end Short2755.Primary.RootGame.Alias29.External.Sm

-- rss41004

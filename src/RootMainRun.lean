import RootMainRate
namespace Short2755.Primary.RootGame.Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]
    (P : Prm G D) (covered : List D → D → Prop) (C : List D)
    {x : ℚ} (lo : 0 ≤ x) (hi : x ≤ 1)
    (other : expectedValue P.oth (fun b => ind (b = true)) ≤ ENNReal.ofReal (x:ℝ))
    (target : Ycov P covered C ≤ ENNReal.ofReal (x:ℝ))

include lo hi other target in
theorem countMain (q l : ℕ) (adv : Adv G Msg D) (s : St G Msg D) :
    expectedValue (run P adv q l s) (fun t => ind (seenMain covered C t)) ≤
    hitWeight x q + tailWeight x q * phi covered C s.core := by
  induction q generalizing l adv s with
  | zero =>
    cases adv <;> simp only [run,expectedValue_pure,hitWeight,tailWeight,pow_zero,
      sub_self,Rat.cast_zero,ENNReal.ofReal_zero,Rat.cast_one,ENNReal.ofReal_one,
      zero_add,one_mul] <;>
      by_cases h : seenMain covered C s
    all_goals first | exact (ind_of h).trans_le (seenMainPay _ _ _ h) |
      exact (ind_of_not h).trans_le bot_le
  | succ q ih =>
    by_cases h : seenMain covered C s
    · refine le_trans (b:=(1:ℝ≥0∞)) (expectedValue_le_of_le _ ?_) ?_
      · intro t
        by_cases e : seenMain covered C t
        · exact (ind_of e).le
        · exact (ind_of_not e).trans_le bot_le
      · exact (weights lo hi _).1.symm.le.trans (add_le_add le_rfl
          (le_mul_of_one_le_right bot_le (seenMainPay covered C s h)))
    have z := unseen covered C s h
    rw [z,mul_zero,add_zero]
    cases adv with
    | done => simp only [run,expectedValue_pure,ind_of_not h]; exact bot_le
    | hq x m k =>
      rw [run,expectedValue_bind]
      have p := hqStep_phi_le covered C P x m s
      rw [z,zero_add] at p
      exact propagate lo hi _ _ _ _ (p.trans target) (fun t => ih l (k t.1) t.2)
    | sign m k =>
      cases l with
      | zero => simp only [run,expectedValue_pure,ind_of_not h]; exact bot_le
      | succ l =>
        rw [run,expectedValue_bind]
        have p := signStep_phi_le covered C P m s
        rw [z] at p
        exact propagate lo hi _ _ _ _ (p.trans bot_le) (fun t => ih l (k t.1) t.2)
    | other k =>
      rw [run,expectedValue_bind]
      have p := otherStep_phi_le covered C P _ other s
      rw [z,zero_add] at p
      exact propagate lo hi _ _ _ _ p (fun t => ih l k t)

include lo hi other target in
theorem firstMain (q l : ℕ) (adv : Adv G Msg D) (b e : List D) :
    expectedValue (run P adv q l (initSt b e)) (fun t => ind (seenMain covered C t)) ≤
    hitWeight x q := by
  have h := countMain P covered C lo hi other target q l adv (initSt b e)
  simpa [phi,initSt,emptyCore,ind_of_not] using h
#print axioms firstMain
end
end Short2755.Primary.RootGame.Counter92

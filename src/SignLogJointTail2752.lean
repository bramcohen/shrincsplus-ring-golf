import SignLogWeightedRates2752

/-! SignLogWeighted2752. The eligibility probability is kept as a factor
until the final numerical bound. Both runs use the same hash. -/
namespace Uniform2752.GiveUp.Phys.LogPrefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleComp.EvalDist
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Loaded)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000
attribute [local irreducible] pool footprint stream seed message index

variable {sub : Submission} {Out : Type} {sk : SecretKey} {m : Message} {D : Finset Query}
  {lost : OracleComp HashSpec Bool} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}

variable (R : TableReach (D := D) (initialState sub Program.sign (sk,m)) visit)
    (loaded : Loaded (initialState sub Program.sign (sk,m)) m)
    (pool_in : pool (initialState sub Program.sign (sk,m)) ⊆ D)
    (covers : footprint (liftM (withKeyEvent lost (sub.run .sign (sk,m))) : OracleComp World _) ⊆ D)
    (sep : ∀ q ∈ footprint (liftM lost : OracleComp World Bool), q ∉ Set.range (message (initialState sub Program.sign (sk,m))))
    (inBase : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
      ∀ hq : q ∈ D, (⟨q,hq⟩ : D) ∈ R.base)
    (reads : ∀ h, evalWithAnswerFn h lost = false → Loop.VisitReads (jobPhys mark visit) (initialState sub Program.sign (sk,m)) (2^25) h)
    (rate : FrameRate (initialState sub Program.sign (sk,m)) mark visit lost R.base R.foot)

def signing : RetryPrefix.Signing sub sk m lost (jobPhys mark visit) (2^25) 26 where
  domain := D
  pool_in := pool_in
  covers := covers
  sep := sep
  reads := reads
  access := access (initialState sub Program.sign (sk,m)) mark visit lost R.base R.foot
  ready := fun x hx => ready_start (initialState sub Program.sign (sk,m)) mark visit (fun z => evalWithAnswerFn (extend D ∅ z.1) lost = false) x hx
  keep := by
    intro x _ y same q hq
    have same' : Refresh.Free (lockedRun (initialState sub Program.sign (sk,m)) R.base R.foot []) (2^25) x y := same
    exact (same'.extend_eq (fun hq' => Set.mem_union_left _
      (Set.mem_union_left _ (inBase q hq hq')))).symm
  moves := moves R loaded reads
  rates := rates R loaded reads inBase rate

variable (cover : ∀ h, evalWithAnswerFn h lost = false →
    (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none →
    RetryPrefix.gaveUp (jobPhys mark visit) m (initialState sub Program.sign (sk,m)) (2^25) 26 h = true)

include R loaded pool_in covers sep inBase reads rate cover

theorem joint_weighted :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent lost (sub.run .sign (sk,m)))] ≤
      Pr[fun b => b = false | withRandomOracle lost] *
        ENNReal.ofReal (RetryH.H (1 - 1/120000) (1/10^10) (2^25) 26 : ℝ) :=
  (signing R loaded pool_in covers sep inBase reads rate).joint loaded (by decide) cover

theorem joint :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent lost (sub.run .sign (sk,m)))] ≤ (1 : ENNReal) / 2^395 := by
  refine (joint_weighted R loaded pool_in covers sep inBase reads rate cover).trans ?_
  have h : (RetryH.H (1 - 1/120000) (1/10^10) (2^25) 26 : ℝ) ≤ ((1/2^395 : ℚ) : ℝ) :=
    Rat.cast_le.mpr (RetryH.tail _ _ (by norm_num) le_rfl (by norm_num) le_rfl)
  refine (mul_le_of_le_one_left' probEvent_le_one).trans ((ENNReal.ofReal_le_ofReal h).trans_eq ?_)
  norm_num [ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow]

#print axioms signing
#print axioms joint_weighted
#print axioms joint
end
end Uniform2752.GiveUp.Phys.LogPrefix

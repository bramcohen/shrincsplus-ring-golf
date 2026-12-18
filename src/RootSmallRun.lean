import RootMainOne
namespace Short2755.Primary.RootGame.Counter92
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
variable {Msg : Type} [DecidableEq Msg] (F : Frozen) {a : Bad} (o : Ordinary F a)
    (oth : ProbComp Bool) (adv : Adv Salt Msg Digest) (q L N : ℕ)
local notation "A" => oracleAcc F
local notation "D" => goodDigest F o
local notation "R" => params (2^26) A D oth
local notation "U" => tapeSample (2^26) A D oth adv q L N
theorem runCap (P : Prm Salt Digest) (l l' : ℕ) (s : St Salt Msg Digest)
    (hl : min q l = min q l') :
    run P adv q l s = run P adv q l' s := by
  induction q generalizing l l' adv s with
  | zero => cases adv <;> rfl
  | succ q ih =>
    cases adv with
    | done => rfl
    | hq r m k =>
      rw [run,run]
      congr 1
      funext p
      exact ih _ _ _ _ (by omega)
    | sign m k =>
      cases l <;> cases l' <;> try omega
      · rfl
      rw [run,run]
      congr 1
      funext p
      exact ih _ _ _ _ (by omega)
    | other k =>
      rw [run,run]
      congr 1
      funext p
      exact ih _ _ _ _ (by omega)

theorem capGame (P : Prm Salt Digest) (h : q ≤ L) :
    detGame P adv q L = detGame P adv q q := by
  unfold detGame
  rw [runCap adv q P L q _ (by simp [h])]

theorem emptyBad (P : Prm Salt Digest) (covered : List Digest → Digest → Prop) :
    Pr[detBad covered | detGame P adv 0 L] = 0 := by
  have h : run P adv 0 L (initSt [] []) = pure (initSt [] []) := by cases adv <;> rfl
  rw [probEvent_eq_ev_ind,detGame,h,expectedValue_bind,expectedValue_pure,expectedValue_pure]
  apply ind_of_not
  simp [detBad,advSeen,initSt,emptyCore]
#print axioms capGame
#print axioms emptyBad
end
end Short2755.Primary.RootGame.Counter92

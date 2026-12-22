import Uniform2754CompleteMix
import Uniform2754OrderedStartRowCharge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option Elab.async false

namespace Forest.Physical.Start
open Coins Coins.Account Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths Coins.Account.CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open HighSource.Return.OrbitBill

open _root_.Short2755.Primary.RootGame.Alias29 (Site)

open _root_.Uniform2754.OrderedStart.Pivot (prior depth seenExposure bounded)

namespace Seeds

variable {k : Fin 3} {d s : ℕ} {P : Ticket → Prop} {T : Finset Seed}


variable {B : ℕ} {y : Site}


variable {n j : ℕ} {b : Bucket n} {x : Ticket} {vs : Fin n → Role}



open Wide.Repair.Hybrid Coins.Account.CarrierTapePaid

variable {bs : List ℕ} {g : ℕ} {K T : Finset (Fin n)} {v : DrawRanks n}
    {S : Fin n → Finset Seed} {t : Tape} {q f : ℕ} {R : Ranks (Fin n)}
    {M : Policies} {u : Archive n} {flags : Fin n → Bool}

open HighSource.Rolling Coins.Account.Colors Coins.Account.CarrierClose
open Coins.Account.CarrierSupply Coins.Account.CarrierRolled Coins.Account.CarrierAccept

def chooseSet (R : Finset (Fin n)) (i : Fin n) : ℚ × ℚ :=
  if i ∈ R then (0,1) else (1,0)

theorem chosenCost (R : Finset (Fin n)) (Y : Rolling.Table) :
    expanded (chooseSet R) Y = degreeRate R.card Y := by
  induction n generalizing Y with
  | zero =>
    have eq : R = ∅ := by ext i;exact Fin.elim0 i
    simp [expanded,states,Account.census,eq,degreeRate]
  | succ n ih =>
    let U := univ.filter fun i : Fin n => i.succ ∈ R
    have e : (fun i : Fin n => chooseSet R i.succ) = chooseSet U := by
      funext i
      simp [chooseSet,U]
    have count : R.card = (if 0 ∈ R then 1 else 0) + U.card := by
      have all {m : ℕ} (A : Finset (Fin m)) :
          A.card = ∑ i : Fin m, if i ∈ A then 1 else 0 := by
        rw [←sum_filter,filter_mem_eq_inter,univ_inter]
        simp
      rw [all R,Fin.sum_univ_succ,all U]
      simp only [U,mem_filter,mem_univ,true_and]
    rw [expandOne,e,ih,ih,count]
    by_cases a : 0 ∈ R
    · simp only [chooseSet,if_pos a,zero_mul,one_mul,zero_add,Nat.one_add,degreeRate]
    simp only [chooseSet,if_neg a,zero_mul,one_mul,add_zero,zero_add]

theorem exactSet (R : Finset (Fin n)) (Y : Rolling.Table) :
    (∑ a ∈ (states n).filter (fun a => occupied a = R), Y (Account.census a)) =
      degreeRate R.card Y := by
  rw [←chosenCost,sum_filter,expanded]
  apply sum_congr rfl
  intro a _
  by_cases e : occupied a = R
  · rw [if_pos e,←e]
    have unit (i : Fin n) : CarrierEncode.weight (chooseSet (occupied a) i) (a i) = 1 := by
      by_cases h : a i = .none <;> simp [CarrierEncode.weight,chooseSet,occupied,h]
    simp only [unit,prod_const_one,one_mul]
  rw [if_neg e]
  have bad : ∃ i, ¬ (i ∈ occupied a ↔ i ∈ R) := by
    by_contra! h
    exact e (Finset.ext h)
  obtain ⟨i,h⟩ := bad
  have z : CarrierEncode.weight (chooseSet R i) (a i) = 0 := by
    by_cases p : a i = .none <;> simp [occupied,p] at h <;> simp [CarrierEncode.weight,chooseSet,p,h]
  rw [prod_eq_zero (mem_univ i) z,zero_mul]

#print axioms Seeds.exactSet
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

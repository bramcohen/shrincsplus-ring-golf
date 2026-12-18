import Uniform2754OrdinaryHistoryProbePickAdjEarlyPoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Signed

open Paired Paired.History2754Arrival
variable {H : Type} [DecidableEq H] {u b : ℕ} {g : H → Status}


open Reentry.Partial Reentry.Partial.Flex
open Reentry.Partial.Flex.Wide.History2754.Witness.Repeated


theorem releaseAll {a i r t : ℕ} {m : Bool} (ok : r=1 ∨ r=2 ∨ r=4)
    :
    ageRate b t (.released a i r m) ≤
      (if r=4 ∧ m=true then (8:ℚ) else if r=2 ∧ m=true then 4 else 2)/2048 := by
  have g := radBill r (t-(4*a+i+1))
  unfold ageRate
  dsimp only
  rcases ok with rfl|rfl|rfl <;> cases m <;>
    first
    | norm_num [prepaid] at g ⊢
      have h := Nat.cast_le (α:=ℚ) |>.mpr g
      push_cast at h
      linarith only [h]


def outerAt (w : ℕ) (g : H → Status) (x : H) :=
  ∃ a,w ≤ a ∧ tagged g a 4 x

theorem outerCount (un : Paired.History2754Arrival.unique g) (w : ℕ)
    (S : Finset H) (members : ∀ x ∈ S,earlyPool g x) :
    (S.filter (outerAt w g)).card ≤ 6-w := by
  let T := S.filter (outerAt w g)
  have sub : T ⊆ (Ico w 6).biUnion (fun a => S.filter (tagged g a 4)) := by
    intro x hx
    obtain ⟨p,a,wa,t,e⟩ := mem_filter.mp hx
    have bound : a < 6 := by
      rcases members x p with pending|⟨v,i,r,m,f,l⟩
      · rw [e] at pending
        contradiction
      rw [e] at f
      exact Nat.lt_succ_of_le ((Status.released.inj f).1.trans_le l)
    exact mem_biUnion.mpr ⟨a,mem_Ico.mpr ⟨wa,bound⟩,mem_filter.mpr ⟨p,t,e⟩⟩
  have single (a : ℕ) : (S.filter (tagged g a 4)).card ≤ 1 :=
    card_le_one.mpr fun _ hx _ hy =>
      un a 4 (Or.inr rfl) _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (fun a _ => single a)).trans ?_
  simp

theorem outerPoint (hu : Width u)
    (dom : Paired.History2754Arrival.domain b g)
    (x : H) (pool : earlyPool g x) (i j w : ℕ) (low : 28 ≤ i) (hi : i < 36)
    (depth : j ≤ 8) (whenOld : 4*w + 11 ≤ i+1) :
    2048 * startCost u b i j (g x) ≤
      if outerAt w g x then 8 else if extraAt w g x then 4 else if recentAt w g x then 2 else 1 := by
  have e := startAge (b:=b) hu low hi depth (g x)
  rcases pool with p|⟨a,t,r,m,p,_⟩
  · rw [p,ageRate] at e
    rw [p]
    split_ifs <;> linarith
  have d := dom x
  rw [p] at d e ⊢
  by_cases late : w ≤ a
  · have active : recentAt w g x := ⟨a,t,r,m,p,late⟩
    simp only [if_pos active]
    have cap := e.trans (releaseAll d.2.2.1)
    by_cases outer : r=4 ∧ m=true
    · have key : outerAt w g x := ⟨a,late,t,by rw [p,outer.1,outer.2]⟩
      rw [if_pos key]
      rw [if_pos outer] at cap
      linarith
    rw [if_neg outer] at cap
    by_cases c : r=2 ∧ m=true
    · have extra : extraAt w g x := ⟨a,late,t,by rw [p,c.1,c.2]⟩
      rw [if_pos extra]
      rw [if_pos c] at cap
      split_ifs <;> linarith
    rw [if_neg c] at cap
    split_ifs <;> linarith
  have small : t < 4 := d.2.1
  have cap := e.trans (normalBound d.2.2.1 (by omega))
  split_ifs <;> linarith

#print axioms outerCount
#print axioms outerPoint
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

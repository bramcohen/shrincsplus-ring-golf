import Uniform2754IncompleteD1DiscountDates
import Uniform2754IncompleteD1FinalCount
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open LateCount.Full.Alive LateCount.Full.Alive.Prefix
variable {q : ℕ} {j : Fin 44}

def validRoute (k : Fin 3) (a : RouteCase q j) :=
  LateCount.Full.Alive.Prefix.Legal k (dummy a.1) (fun i => dummy (a.2.1 i)) a.2.2

def endState (k : Fin 3) (a : RouteCase q j) := stateFor k a (j.val+1)

def profileAt (q : ℕ) (s : LateCount.Full.Alive.Prefix.State) :=
  summary q s.count (min s.count (highCount s))

def choicesFor (k : Fin 3) (a : RouteCase q j) :=
  (recent k a).powersetCard (min (recent k a).card (highCount (endState k a)))

theorem choicesExist (k : Fin 3) (a : RouteCase q j) : (choicesFor k a).Nonempty := by
  obtain ⟨s,sub,c⟩ := exists_subset_card_eq
    (min_le_left (recent k a).card (highCount (endState k a)))
  exact ⟨s,mem_powersetCard.mpr ⟨sub,c⟩⟩

def bestCharge (k : Fin 3) (a : RouteCase q j) :=
  (choicesFor k a).inf' (choicesExist k a) (chargeFor k a)

theorem bestNN (k : Fin 3) (a : RouteCase q j) : 0 ≤ bestCharge k a :=
  le_inf' _ _ fun _ _ => releasedNN _ _ _

theorem bestFee (k : Fin 3) (a : RouteCase q j) (legal : validRoute k a) (d : ℕ) :
    caseMass k j a * (caseProfile k j a).vector d ≤
      bestCharge k a * (profileAt q (endState k a)).vector d := by
  obtain ⟨s,hs,least⟩ := exists_min_image (choicesFor k a) (chargeFor k a) (choicesExist k a)
  have e : bestCharge k a = chargeFor k a s :=
    le_antisymm (inf'_le _ hs) (le_inf' _ _ least)
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hs
  have h := caseSummary k a s sub d
  rw [card] at h
  unfold profileAt
  rw [e,show (endState k a).count = (recent k a).card from pathCount k a legal]
  exact h

theorem bestBelow (k : Fin 3) (a : RouteCase q j) {s : Finset (Fin q)}
    (sub : s ⊆ recent k a) (hi : s.card ≤ highCount (endState k a)) :
    bestCharge k a ≤ chargeFor k a s := by
  obtain ⟨t,st,tr,card⟩ := exists_subsuperset_card_eq sub (le_min (card_le_card sub) hi)
    (min_le_left _ _)
  exact le_trans (inf'_le _ (mem_powersetCard.mpr ⟨tr,card⟩)) (chargeAnti k a st)

theorem bestDiscount (k : Fin 3) (a : RouteCase q j) (legal : validRoute k a) :
    ∃ s ⊆ recent k a, s.card = (eligibleDays k a (stateFor k a)).card ∧
      (∀ t ∈ eligibleDays k a (stateFor k a), ∃ i ∈ s, lastDates k a i = t+1 ∧
        2 ≤ (Layout.siteGap k (dummy a.1) (dummy (a.2.1 i)) (t+1)).natAbs) ∧
      bestCharge k a ≤ chargeFor k a s := by
  obtain ⟨s,sub,card,hi,hit⟩ := rebateWitness k a legal (stateFor k a)
    (fun t _ => (pathFacts legal t).2.2)
  exact ⟨s,sub,card,hit,bestBelow k a sub (hi.trans (min_le_right _ _))⟩

theorem illegalZero (k : Fin 3) (a : RouteCase q j) (h : ¬validRoute k a) :
    caseMass k j a = 0 := by
  unfold caseMass routeWeight
  unfold validRoute at h
  rw [if_neg h,zero_div,zero_div]

#print axioms bestDiscount
#print axioms bestFee
#print axioms bestBelow
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

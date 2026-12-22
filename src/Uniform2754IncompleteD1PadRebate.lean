import Uniform2754IncompleteD1CaseFee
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

open Layout LateCount.Full.Alive.Prefix
variable {q : ℕ} {j : Fin 44}

def chargeFor (k : Fin 3) (a : RouteCase q j) (s : Finset (Fin q)) :=
  releasedMass k a (fun i => decide (i ∈ s))

theorem chargeAnti (k : Fin 3) (a : RouteCase q j) {s t : Finset (Fin q)}
    (sub : s ⊆ t) : chargeFor k a t ≤ chargeFor k a s := by
  unfold chargeFor releasedMass
  apply mul_le_mul_of_nonneg_left _ (caseNonneg _ _ _)
  apply prod_le_prod
  · intro i _
    exact zero_le_one.trans (releaseLarge _ _ _ _ _)
  intro i _
  by_cases h : i ∈ t
  · have g := releaseLarge j.val (lastDates k a i)
      (Stopped.centered k (dummy a.1) (fun z => dummy (a.2.1 z)) i (j.val+1))
      (siteGap k (dummy a.1) (dummy (a.2.1 i)) (lastDates k a i)) (decide (i ∈ s))
    unfold extras
    rw [releaseLane,if_pos (Or.inl (decide_eq_true h))]
    exact g
  have hs : i ∉ s := fun e => h (sub e)
  simp only [extras,h,hs,decide_false,le_refl]

/-- The numerical fold may record more high labels than the actual rebates.
Filling the remaining positions can only decrease the charge. -/
theorem padRebate (k : Fin 3) (a : RouteCase q j) (s : Finset (Fin q))
    (sub : s ⊆ recent k a) (h : ℕ) (lo : s.card ≤ h) (hi : h ≤ (recent k a).card)
    (d : ℕ) :
    caseMass k j a * (caseProfile k j a).vector d ≤
      chargeFor k a s * (summary q (recent k a).card h).vector d := by
  obtain ⟨t,st,tr,card⟩ := exists_subsuperset_card_eq sub lo hi
  rw [←card]
  refine (caseSummary k a t tr d).trans (mul_le_mul_of_nonneg_right (chargeAnti k a st) ?_)
  have lim := summarySize q (recent k a).card t.card
    (by simpa using card_le_univ (recent k a)) (card_le_card tr)
  have room : 9^countSize (summary q (recent k a).card t.card) < 2^(4*q+1) := by
    rw [lim,pow_succ,pow_mul]
    have e := Nat.pow_le_pow_left (show 9 ≤ 2^4 by decide) q
    have pos : 0 < (2^4)^q := by positivity
    omega
  rw [(profileEncoded _ _ room).value]
  positivity

#print axioms padRebate
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

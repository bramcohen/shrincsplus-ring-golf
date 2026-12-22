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


open Layout LateCount.Full.Alive LateCount.Full.Alive.Prefix
variable {q : ℕ} {j : Fin 44}

def Stored (k : Fin 3) (x : Ticket) (j : ℕ) (H : Ticket → Prop) (r fee : ℕ)
    (paid : Prop) :=
  Dormant k x j H r fee ∧
    (∀ v, H v → ∀ d, Release k (Event.path k x) r H d → fee = priorFee d ∨ paid)

theorem storedBound {k : Fin 3} {x v : Ticket} {j r fee : ℕ} {H : Ticket → Prop}
    {paid : Prop} [Decidable paid] (h : Stored k x j H r fee paid) (hit : H v) (c : Prop) :
    releaseLane j r c (siteGap k x v r) (decide paid) ≤ (fee : ℚ) := by
  obtain ⟨dorm,ok⟩ := h
  cases dorm with
  | virgin e => simp [releaseLane]
  | @released r d fee rel charge =>
    have one : (1 : ℚ) ≤ fee := by
      rcases charge with h|⟨_,h⟩
      · rw [h]
        unfold priorFee
        split_ifs <;> norm_num
      · simp [h]
    unfold releaseLane
    split
    · exact one
    rename_i no
    have eq := (ok v hit d rel).resolve_right (fun p => no (.inl (decide_eq_true p)))
    have site := rel.site v hit
    have small := rel.small
    unfold shifted _root_.Short2755.Primary.RootGame.Alias29.Geometry.same at site
    rw [eq,show siteGap k x v r = d by unfold siteGap; omega]

theorem finalStored (k : Fin 3) (a : RouteCase q j) (u : Finset (Fin q))
    (H : Fin q → Ticket → Prop) (fee : Fin q → ℕ)
    (hit : ∀ i, H i (dummy (a.2.1 i)))
    (idle : ∀ i ∉ busy k (dummy a.1) (fun b => dummy (a.2.1 b)) a.2.2 (j.val+1),
      Stored k (dummy a.1) j.val (H i) (lastDates k a i) (fee i) (i ∈ u))
    (one : ∀ i, 1 ≤ fee i) :
    (∏ i, extras k j.val (dummy a.1) (fun b => dummy (a.2.1 b)) (lastDates k a)
      (fun b => decide (b ∈ u)) i) ≤ ∏ i, (fee i : ℚ) := by
  apply prod_le_prod (fun i _ => zero_le_one.trans (releaseLarge _ _ _ _ _))
  intro i _
  by_cases h : i ∈ busy k (dummy a.1) (fun b => dummy (a.2.1 b)) a.2.2 (j.val+1)
  · have date : lastDates k a i = j.val+1 := finalBusy _ _ _ _ _ h
    rcases mem_union.mp h with active|wait
    · have center : Stopped.centered k (dummy a.1) (fun b => dummy (a.2.1 b)) i
          (j.val+1) := (mem_active.mp active).2
      simp only [releaseLane,date,center,and_self,or_true,if_true]
      exact_mod_cast one i
    · simp [waiting_done] at wait
  exact storedBound (idle i h) (hit i) _

#print axioms finalStored
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

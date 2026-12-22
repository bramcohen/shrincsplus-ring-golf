import Uniform2754LatePrefixTail
import Uniform2754IncompleteD1RebateSlots
import Uniform2754IncompleteD1PadRebate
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

theorem readExtra {k : Fin 3} {x y : Ticket} {r : ℕ}
    (h : 2 ≤ (LateCount.Full.Alive.Prefix.gap k x y r).natAbs) :
    2 ≤ (Layout.siteGap k x y r).natAbs := by
  have nz : LateCount.Full.Alive.Prefix.gap k x y r ≠ 0 := by omega
  obtain ⟨small,site⟩ := gap_site nz
  unfold shifted _root_.Short2755.Primary.RootGame.Alias29.Geometry.same at site
  unfold Layout.siteGap
  omega

def eligibleDays (k : Fin 3) (a : RouteCase q j)
    (states : ℕ → LateCount.Full.Alive.Prefix.State) :=
  discounts (rowFor k q j.val) (extraAt k (dummy a.1) (fun i => dummy (a.2.1 i)) a.2.2) states

theorem discountLabel (k : Fin 3) (a : RouteCase q j)
    (legal : LateCount.Full.Alive.Prefix.Legal k (dummy a.1)
      (fun i => dummy (a.2.1 i)) a.2.2)
    (states : ℕ → LateCount.Full.Alive.Prefix.State) (t : ℕ) (ht : t ∈ eligibleDays k a states) :
    ∃ i ∈ recent k a, lastDates k a i = t+1 ∧
      2 ≤ (Layout.siteGap k (dummy a.1) (dummy (a.2.1 i)) (t+1)).natAbs := by
  obtain ⟨time,extra,disc⟩ := mem_filter.mp ht
  have le : t ≤ j.val := Nat.le_of_lt_succ (mem_range.mp time)
  have late : j.val ≤ t+8 := ((rebate_spec _ _ _).mp disc).1
  obtain ⟨i,_,date,off⟩ := final_late legal le late extra
  refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,date,readExtra off⟩
  rw [show lastDates k a i = t+1 from date]
  unfold firstDate
  split <;> omega

theorem rebateWitness (k : Fin 3) (a : RouteCase q j)
    (legal : LateCount.Full.Alive.Prefix.Legal k (dummy a.1)
      (fun i => dummy (a.2.1 i)) a.2.2)
    (states : ℕ → LateCount.Full.Alive.Prefix.State)
    (seen : ∀ t ≤ j.val+1, Recorded k (dummy a.1)
      (fun i => dummy (a.2.1 i)) a.2.2 t (states t)) :
    ∃ s ⊆ recent k a, s.card = (eligibleDays k a states).card ∧
      s.card ≤ min (recent k a).card (highCount (states (j.val+1))) ∧
      ∀ t ∈ eligibleDays k a states, ∃ i ∈ s, lastDates k a i = t+1 ∧
        2 ≤ (Layout.siteGap k (dummy a.1) (dummy (a.2.1 i)) (t+1)).natAbs := by
  let U := eligibleDays k a states
  choose f spec using fun t : ↥U => discountLabel k a legal states t.val t.property
  have sub : U.attach.image f ⊆ recent k a := by
    intro i hi
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    exact (spec t).1
  have eq : (U.attach.image f).card = U.card := by
    rw [card_image_of_injOn,card_attach]
    intro t _ u _ h
    have e := (spec t).2.1
    rw [h,(spec u).2.1] at e
    exact Subtype.ext (Nat.succ.inj e.symm)
  have cnt : U.card ≤ highCount (states (j.val+1)) :=
    discountSlots (r:=rowFor k q j.val) states
      (fun t ht => seen t (Nat.le.step ht)) (seen _ le_rfl)
  refine ⟨_,sub,eq,le_min (card_le_card sub) (eq.le.trans cnt),?_⟩
  intro t ht
  let a' : ↥U := ⟨t,ht⟩
  exact ⟨f a',mem_image_of_mem _ (mem_attach _ _),(spec a').2⟩

def highAt (k : Fin 3) (a : RouteCase q j) (s : LateCount.Full.Alive.Prefix.State) :=
  min (recent k a).card (highCount s)

theorem discountedCase (k : Fin 3) (a : RouteCase q j)
    (legal : LateCount.Full.Alive.Prefix.Legal k (dummy a.1)
      (fun i => dummy (a.2.1 i)) a.2.2)
    (states : ℕ → LateCount.Full.Alive.Prefix.State)
    (seen : ∀ t ≤ j.val+1, Recorded k (dummy a.1)
      (fun i => dummy (a.2.1 i)) a.2.2 t (states t)) :
    ∃ s ⊆ recent k a, s.card = (eligibleDays k a states).card ∧
      (∀ t ∈ eligibleDays k a states, ∃ i ∈ s, lastDates k a i = t+1 ∧
        2 ≤ (Layout.siteGap k (dummy a.1) (dummy (a.2.1 i)) (t+1)).natAbs) ∧
      ∀ d, caseMass k j a * (caseProfile k j a).vector d ≤
        chargeFor k a s * (summary q (recent k a).card (highAt k a (states (j.val+1)))).vector d := by
  obtain ⟨s,sub,card,hi,hit⟩ := rebateWitness k a legal states seen
  exact ⟨s,sub,card,hit,fun d => padRebate k a s sub _ hi (min_le_left _ _) d⟩

#print axioms discountedCase
#print axioms rebateWitness
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

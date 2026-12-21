import Uniform2754LatePrefixAccount

/-! Previously discounted lanes are disjoint from this date's
observations. Only a new discount affects the current release product. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {D : Finset (Fin n)} {i : Fin n}

theorem Discounts.off (h : Discounts k x y tr t D) (le : t ≤ j) (mem : i ∈ D) :
    i ∉ touched k x y tr t := by
  obtain ⟨u,lt,_,_,_,eq,_⟩ := h.dates i mem
  intro hit
  have bound : t+1 ≤ observed k x y tr (j+1) i :=
    (lastObs_bound _ _ _).2.2 _ (Nat.succ_le_succ le) (mem_touched.mp hit)
  omega

theorem Discounts.fresh (h : Discounts k x y tr t D) (le : t ≤ j)
    (A : Finset (Fin n)) (hit : i ∈ touched k x y tr t) :
    releaseCost k x y t (D ∪ A) i = releaseCost k x y t A i := by
  have off : i ∉ D := fun e => h.off le e hit
  simp [releaseCost,off]

theorem Discounts.account (h : Discounts k x y tr t D) (legal : Legal k x y tr)
    (le : t ≤ j) {A : Finset (Fin n)} (new : A ⊆ touched k x y tr t) :
    (∏ i, (owed k x y tr (t+1) (D ∪ A) i : ℚ)) *
      (∏ i ∈ newUses tr t, (owed k x y tr t D i : ℚ)) =
    (∏ i, (owed k x y tr t D i : ℚ)) *
      ∏ i ∈ touched k x y tr t, (releaseCost k x y t A i : ℚ) := by
  have eq : ∀ i ∉ touched k x y tr t, i ∈ D ∪ A ↔ i ∈ D := by
    intro i off
    rw [mem_union,or_iff_left (fun e => off (new e))]
  rw [Prefix.account legal eq]
  exact congrArg (_ * ·) (prod_congr rfl fun i hi => congrArg Nat.cast (h.fresh le A hi))

theorem active_unit (A : Finset (Fin n)) (hit : i ∈ active k x y tr t) :
    releaseCost k x y t A i = 1 := by
  have b (u v : Bool) : ((u.toNat : ℤ) - v.toNat).natAbs = 1 ∨ (u.toNat : ℤ) - v.toNat = 0 := by
    revert u v; decide +kernel
  unfold releaseCost
  rw [active_gap hit]
  rcases b (Event.turn (y i) t) (Event.turn x t) with e|e
  · simp [priorFee,e]
  · simp [e]

#print axioms Discounts.account
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

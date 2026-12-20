import Uniform2754LatePrefixAvoid

/-! Read the pool of newly activated lanes from the current action
and identify the pending lanes at the next date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {i : Fin n}

theorem singles_iff : i ∈ singles tr t ↔ ∃ z, atTime tr t = some (.inl (i,z)) := by
  rw [singles,mem_filter, and_iff_right (mem_univ _),singleAt]
  constructor
  · rintro ⟨s,z,rfl,e⟩
    exact ⟨z,by simpa [atTime,s.isLt] using e⟩
  · rintro ⟨z,e⟩
    unfold atTime at e
    split at e
    · exact ⟨_,z,rfl,e⟩
    · contradiction

theorem waiting_iff : i ∈ waiting tr (t+1) ↔
    ∃ p z, atTime tr t = some (.inr p) ∧ p z = i := by
  simp only [waiting,mem_filter,mem_univ,true_and,pending,Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨s,p,z,rfl,e,rfl⟩
    exact ⟨p,z,by simpa [atTime,s.isLt] using e,rfl⟩
  · rintro ⟨p,z,e,rfl⟩
    unfold atTime at e
    split at e
    · exact ⟨_,p,z,rfl,e,rfl⟩
    · contradiction

theorem uses_idle (h : atTime tr t = none) : newUses tr t = ∅ := by
  ext i
  simp [newUses,singles_iff,waiting_iff,h]

theorem uses_single {z : Bool} (h : atTime tr t = some (.inl (i,z))) :
    newUses tr t = {i} := by
  ext a
  simp [newUses,singles_iff,waiting_iff,h,eq_comm]

theorem uses_pair {p : Bool → Fin n} (h : atTime tr t = some (.inr p)) :
    newUses tr t = univ.image p ∧ waiting tr (t+1) = univ.image p := by
  have e : waiting tr (t+1) = univ.image p := by
    ext a
    simp [waiting_iff,h]; grind
  exact ⟨by ext a; simp [newUses,e,singles_iff,h],e⟩

theorem Legal.inactive (h : Legal k x y tr) (hi : i ∈ newUses tr t) :
    i ∉ busy k x y tr t := by
  rcases mem_union.mp hi with single|pair
  · obtain ⟨u,z,rfl,e⟩ := (mem_filter.mp single).2
    obtain ⟨off,no,_⟩ := h.single u i z e
    exact fun mem => (mem_union.mp mem).elim off (fun m => no (mem_filter.mp m).2)
  · obtain ⟨u,p,z,time,e,rfl⟩ := (mem_filter.mp pair).2
    rw [←Nat.succ.inj time]
    exact pair_not_busy h u p e z

theorem waiting_done (tr : Trace n j) : waiting tr (j+1) = ∅ := by
  ext i
  simp [waiting_iff,atTime]

#print axioms Legal.inactive
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

import Uniform2754LatePrefixDiscounts
import Uniform2754LatePrefixCompatible
import Uniform2754LatePrefixBalance

/-! Account for each lane's release fee while it remains inactive.
A pending lane has already spent its old fee, even though the new
release will only be observed on the following date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {D D' : Finset (Fin n)}
variable {i : Fin n}

def owed (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ)
    (D : Finset (Fin n)) (i : Fin n) : ℕ :=
  let r := observed k x y tr t i
  if i ∈ busy k x y tr t ∨ r = 0 ∨ i ∈ D then 1 else priorFee (gap k x (y i) r)

def releaseCost (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (t : ℕ)
    (D : Finset (Fin n)) (i : Fin n) : ℕ :=
  let d := gap k x (y i) (t+1)
  if d = 0 ∨ i ∈ D then 1 else priorFee d

theorem owed_busy (D : Finset (Fin n)) (h : i ∈ busy k x y tr t) :
    owed k x y tr t D i = 1 := by simp [owed,h]

theorem owed_next (h : Legal k x y tr) (D : Finset (Fin n)) (hit : i ∈ touched k x y tr t) :
    owed k x y tr (t+1) D i = releaseCost k x y t D i := by
  have time : observed k x y tr (t+1) i = t+1 := by rw [observed_next,observedAt,if_pos hit]
  have off : i ∉ waiting tr (t+1) := fun w => h.wait_off w hit
  obtain ⟨small,site⟩ := touched_gap h hit
  have eq : central k x y i (t+1) ↔ gap k x (y i) (t+1) = 0 := centered_lift small site
  have busyEq : i ∈ busy k x y tr (t+1) ↔ gap k x (y i) (t+1) = 0 := by
    simp only [busy,mem_union,off,or_false,active_next,hit,true_and,eq]
  simp only [owed,time,busyEq,releaseCost,Nat.succ_ne_zero,false_or]

theorem owed_carry (same : ∀ i ∉ touched k x y tr t, i ∈ D' ↔ i ∈ D)
    (off : i ∉ busy k x y tr t ∪ newUses tr t) :
    owed k x y tr (t+1) D' i = owed k x y tr t D i := by
  have off0 := (not_or.mp (mt mem_union.mpr off)).1
  rw [←observation_cover] at off
  obtain ⟨off1,miss⟩ := not_or.mp (mt mem_union.mpr off)
  have time : observed k x y tr (t+1) i = observed k x y tr t i := by
    rw [observed_next,observedAt,if_neg miss]
  simp only [owed,time,off0,off1,same i miss]

theorem account (h : Legal k x y tr)
    (same : ∀ i ∉ touched k x y tr t, i ∈ D' ↔ i ∈ D) :
    (∏ i, (owed k x y tr (t+1) D' i : ℚ)) *
      (∏ i ∈ newUses tr t, (owed k x y tr t D i : ℚ)) =
    (∏ i, (owed k x y tr t D i : ℚ)) *
      ∏ i ∈ touched k x y tr t, (releaseCost k x y t D' i : ℚ) := by
  refine fee_transfer _ _ _ _ _ _ _ (observation_cover k x y tr t)
    (disjoint_left.mpr fun i b a => h.inactive a b) ?_ ?_ ?_ ?_
  · intro i hi; rw [owed_busy _ hi,Nat.cast_one]
  · intro i hi; rw [owed_busy _ hi,Nat.cast_one]
  · intro i hi; rw [owed_next h _ hi]
  · intro i hi; rw [owed_carry same hi]

#print axioms account
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

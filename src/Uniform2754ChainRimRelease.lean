import Uniform2754ChainRimOwners
import Uniform2754ChainRimLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run}

open Wide.History2754.Witness.Repeated Bands

variable {g : H → Status} {u : ℕ} {j : H}

omit [DecidableEq H] in
theorem commonStatus (g : H → Status) (h : j ∈ Assignment.common r b) :
    status g r b j = g j := by
  obtain ⟨hr,hb⟩ := (mem_filter.mp h).2
  simp [status,Wide.plainAfter,afterwards,Status.after,hr,hb,Choice.shape]

theorem newStatus (j : H) (ok : Well 7 g) {p : H → Run} (hr : p ∈ Wide.available u 7 g)
    (hb : b ∈ Wide.available u 8 (Cohorts.moved 7 g p))
    (h : j ∈ Assignment.extra (Choice.plain ∘ p) b) :
    ∃ i, i < 4 ∧ ∃ w m,(w=1 ∨ w=2) ∧ status g (Choice.plain ∘ p) b j = .released 7 i w m := by
  obtain ⟨late,notCommon⟩ := mem_sdiff.mp h
  have dark : b j = .dark := (mem_filter.mp late).2
  have hit : p j ≠ .dark := by
    intro e
    exact notCommon (mem_filter.mpr ⟨mem_univ _,by simp [e,dark]⟩)
  have inactive : (Cohorts.moved 7 g p j).live ≠ true :=
    fun t => Cohorts.activeLive hb (mem_filter.mpr ⟨mem_univ _,t⟩) dark
  have s : status g (Choice.plain ∘ p) b j = Cohorts.moved 7 g p j := by
    simp only [status,Wide.plainAfter,dark,Status.after,Choice.shape,if_true]
    rfl
  rw [s]
  have old := (wellStep ok p hr).ready j
  change Paired.History2754Arrival.regular 8 (Cohorts.moved 7 g p j) at old
  unfold Cohorts.moved afterwards Status.after at old inactive ⊢
  have quiet : ((Choice.plain ∘ p) j).shape ≠ .dark := hit
  rw [if_neg quiet] at old inactive ⊢
  by_cases e : ((((Choice.plain ∘ p) j).shape).atSlot 3).live = true
  · rw [if_pos e] at inactive
    exact (inactive rfl).elim
  rw [if_neg e] at old ⊢
  exact ⟨_,old.2.1,_,_,by simp only [Function.comp_apply,Choice.radius];split <;> simp,rfl⟩

/-- Uniformly over the four possible word-seven release slots. -/
def slotUnits (w : ℕ) (t : Wide.Ticket) :=
  Partial.firstCharge w (1+t.d.val+t.j) (4+t.d.val+t.j)

theorem slotBound {i r w : ℕ} {m : Bool} (hu : Width u) (hi : i < 4)
    (hr : 1 ≤ r) (hw : minimumAge w ≤ minimumAge r) (t : Wide.Ticket) :
    t.rate u 8 (.released 7 i r m) ≤ (slotUnits w t : ℚ) / 2048 := by
  refine (startAge (b:=8) hu (show 28 ≤ 4*8+t.d.val by omega) (by omega) t.small _).trans ?_
  unfold ageRate
  dsimp only
  have p : 1 ≤ (prepaid r m : ℚ) := by
    exact_mod_cast (show 1 ≤ prepaid r m by unfold prepaid; split <;> omega)
  refine (div_le_self (by positivity) p).trans ?_
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Nat.cast_le.mpr
  unfold slotUnits Partial.firstCharge
  split
  · exact Nat.zero_le _
  rename_i age
  rw [if_neg (by omega)]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  omega

theorem directSlot (ok : Well 7 g) {p : H → Run} (hr : p ∈ Wide.available u 7 g)
    (hb : b ∈ Wide.available u 8 (Cohorts.moved 7 g p))
    (h : j ∈ Assignment.extra (Choice.plain ∘ p) b) (hu : Width u) (t : Wide.Ticket) :
    t.rate u 8 (status g (Choice.plain ∘ p) b j) ≤ (slotUnits 2 t : ℚ) / 2048 := by
  obtain ⟨i,hi,w,m,hw,e⟩ := newStatus j ok hr hb h
  rw [e]
  apply slotBound hu hi (by omega)
  rcases hw with rfl|rfl <;> decide

#print axioms directSlot
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

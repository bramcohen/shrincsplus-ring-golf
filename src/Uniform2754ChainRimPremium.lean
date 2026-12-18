import Uniform2754ChainRimRelease
import Uniform2754SmallDueOuter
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

def units (r : ℕ) (m : Bool) : ℕ := if m then 2*r else 2

theorem releasePrice {a t r : ℕ} {m : Bool} (ok : r = 1 ∨ r = 2 ∨ r = 4)
    {u b i j : ℕ} (hu : Width u) (lo : 28 ≤ i) (hi : i < 36) (depth : j ≤ 8) :
    2048 * startCost u b i j (.released a t r m) ≤ (units r m : ℚ) := by
  have s := (startAge (b:=b) hu lo hi depth (.released a t r m)).trans (releaseAll ok)
  rw [←le_div_iff₀' (by norm_num : (0:ℚ)<2048)]
  exact s.trans (by rcases ok with rfl|rfl|rfl <;> cases m <;> norm_num [units])

theorem ageSix {t r : ℕ} {m : Bool} (ok : r = 1 ∨ r = 2 ∨ r = 4)
    {u b i j : ℕ} (hu : Width u) (lo : 28 ≤ i) (hi : i < 36) (depth : j ≤ 8) :
    2048 * startCost u b i j (.released 6 t r m) ≤ (units r m : ℚ) :=
  releasePrice ok hu lo hi depth

theorem lateDuty {i r : ℕ} {m : Bool} (hu : Width u) (hi : i < 4)
    (hr : 1 ≤ r) (t : Wide.Ticket) :
    t.rate u 8 (.released 7 i r m) ≤ (slotUnits 4 t : ℚ) / 2048 := by
  apply slotBound hu hi hr
  rw [show minimumAge 4=8 by decide]
  unfold minimumAge
  split_ifs <;> decide

theorem dutySlot (hu : Width u)
    (dom : Paired.History2754Arrival.domain 8 (afterwards 7 g defer r))
    (hb : b ∈ Wide.available u 8 (afterwards 7 g defer r))
    (h : j ∈ Assignment.extra r b) (t : Wide.Ticket) :
    t.rate u 8 (status g r b j) ≤ (slotUnits 4 t : ℚ) / 2048 := by
  obtain ⟨late,notCommon⟩ := mem_sdiff.mp h
  have dark : b j = .dark := (mem_filter.mp late).2
  have hit : (r j).shape ≠ .dark := by
    intro e
    have quiet : r j = .plain .dark := by
      cases f : r j with
      | plain p => rw [f] at e; exact congrArg Choice.plain e
      | muted a l t => rw [f] at e; contradiction
    exact notCommon (mem_filter.mpr ⟨mem_univ _,quiet,dark⟩)
  have inactive : (afterwards 7 g defer r j).live ≠ true :=
    fun z => Cohorts.activeLive hb (mem_filter.mpr ⟨mem_univ _,z⟩) dark
  have old := dom j
  have stat : status g r b j = afterwards 7 g defer r j := by
    simp only [status,Wide.plainAfter,dark,Status.after,Choice.shape,if_true]
  rw [stat]
  unfold afterwards Status.after at old inactive ⊢
  rw [if_neg hit] at old inactive ⊢
  by_cases e : ((r j).shape.atSlot 3).live = true
  · rw [if_pos e] at inactive
    exact (inactive rfl).elim
  rw [if_neg e] at old ⊢
  refine lateDuty hu old.2.1 ?_ t
  rcases old.2.2.1 with h|h|h <;> omega

#print axioms ageSix
#print axioms dutySlot
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

import Uniform2754SmallDueExact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
variable {z : Fin n → Run}
local notation "T" => afterwards 7 g defer r


def radiusAt (r : Fin n → Choice) : ℕ :=
  if (mutedSet r).card = 0 then 2 else 4

open Wide.History2754.Witness.Repeated
variable {u : ℕ} {j : Fin n} {b : Fin n → Run}

theorem radiusSlot (hu : Width u)
    (dom : Paired.History2754Arrival.domain 8 (afterwards 7 g defer r))
    (hb : b ∈ Wide.available u 8 (afterwards 7 g defer r))
    (h : j ∈ Assignment.extra r b) (t : Wide.Ticket) :
    t.rate u 8 (status g r b j) ≤ (slotUnits (radiusAt r) t : ℚ) / 2048 := by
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

  unfold radiusAt
  split
  next e =>
    have eq : r j = .plain ((r j).run) := by
      by_contra bad
      have hmem : j ∈ mutedSet r := mem_filter.mpr ⟨mem_univ _, bad⟩
      rw [card_eq_zero.mp e] at hmem
      contradiction
    refine slotBound hu old.2.1 ?_ ?_ t <;>
      rw [eq] <;> simp only [Choice.radius] <;> split <;> decide
  next =>
    refine lateDuty hu old.2.1 ?_ t
    rcases old.2.2.1 with h|h|h <;> omega

def adjust (w : ℕ) (c : Cell) : Cell := { c with ctx := { c.ctx with radius := w } }

def radiusPrice (d : Fin 4) (m : Mask) (g : Fin n → Status) (r : Fin n → Choice) : Price8 n :=
  fun v S j => max 0 ((adjust (radiusAt r) (indexedCell d g r (lateSet (afterwards 7 g defer r) S) j)).bill
    n d m v (program n d))

theorem radiusReceipt [Fact _root_.Uniform2754.WarmReplay] (lim : n ≤ 28)
    (old : Paired.History2754Arrival.domain 7 g)
    (dom : Paired.History2754Arrival.domain 8 (afterwards 7 g defer r)) :
    dutyReceipt guide i d m g r (radiusPrice d m g r) := by
  intro z hz _ _
  have hu : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
  let h := clearLast (g:=g) (r:=r) hz
  refine tariffsFromRun (exactPrices h d) hu old (by simpa using lim) (w:=radiusAt r)
    (fun _ hj => radiusSlot hu dom hz hj) ?_
  intro v
  have eq := congrArg (adjust (radiusAt r)) (index_eq h d)
  apply le_trans _ (le_max_right _ _)
  unfold radiusPrice
  apply le_trans _ (le_max_right _ _)
  rw [←support_eq hz,←eq]
  exact le_rfl

#print axioms radiusSlot
#print axioms radiusReceipt
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

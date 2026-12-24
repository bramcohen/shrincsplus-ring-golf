import Uniform2754LightRootTables
import Uniform2754LightTicketTiles
import Uniform2754LightSparsePass
import Uniform2754LightFittedLoad

/-! UNTESTED. Each binomial origin has an independent cap. The only
full menu needed by the last two checks is the saved fourth menu. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace FittedLoad

structure RootWitness (F : FittedLoad) (t : Fin 28) (i : Fin 3) (cap : ℕ) where
  tags : ℕ → ℕ → ℕ
  slots : ℕ → ℕ
  hits : ℕ → ℕ
  v : ℕ → ℕ
  prev : FitMenu.CacheThrough (Event.width i) (t.val+1) (F.base i) F.last tags 4
  middle : FitMenu.checkTwoTags (FitMenu.liveStep (Event.width i) 2 (t.val+1)
    (F.base i 5) (FitMenu.cached (F.base i) tags 4)) slots = true
  last : checkRootHits (FitMenu.liveStep (Event.width i) 1 (t.val+1)
    (F.base i 6) (FitMenu.twoTagMenu (F.base i 5) slots)) hits = true
  prices : ∀ l ≤ t.val+1, FitMenu.sparsePass (Event.width i) 0 (t.val+1)
    (rootMenu (F.base i 6) hits) false false (Paired.Duty.start (Reuse.origin l)) ≤ v l
  units : rowOk (rootTotal (Event.width i) (t.val+1) v,
    (Event.width i)^(t.val+1) * advanceUnit (Event.width i) 0 (t.val+1) (H (t.val+1)))
    (billWeight t i.val) (stagePair 0) cap = true

theorem RootWitness.bound {F : FittedLoad} {t : Fin 28} {i : Fin 3} {cap : ℕ}
    (w : F.RootWitness t i cap) : ((F.inputs t).bill t 0 i.val).2 ≤ cap := by
  let u := Event.width i
  let q := t.val+1
  have num := FitMenu.root_of_two_tables u q (F.base i) F.last _ w.slots w.hits
    (w.prev.exact 4 le_rfl) w.middle w.last
  have total : ticketRoot u q (FitMenu.chain u q (F.base i) F.last 6) ≤ rootTotal u q w.v := by
    rw [num]
    simp only [ticketRoot, rootTotal, lightSumTo_eq]
    refine sum_le_sum fun l hl => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
    have price := w.prices l (Nat.le_of_lt_succ (mem_range.mp hl))
    rw [FitMenu.sparsePass_ticket] at price
    exact price
  apply TicketInputs.bill_le_of_rowOk
  have ok := w.units
  simp only [TicketInputs.ratio, dif_pos i.isLt, ticketRatio,
    if_neg (by decide : (0 : ℕ) ≠ 7), if_pos rfl, ↓reduceIte]
  simp only [rowOk, decide_eq_true_eq] at ok ⊢
  exact ⟨ok.1, (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ total))).trans ok.2⟩

#print axioms RootWitness.bound
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

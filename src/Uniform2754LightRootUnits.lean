import Uniform2754LightRootCache
import Uniform2754LightFittedLoad

/-! UNTESTED. Root evaluation reuses the very same predecessor as row
one. The cap comparison itself only reads the compact root menu. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def rootUnits (t : Fin 28) (i : Fin 3) (p : Menu) (hits : ℕ → ℕ) :=
  let q := t.val+1
  let u := Event.width i
  leastUnit (ticketRoot u q (rootMenu p hits), u^q * advanceUnit u 0 q (H q))
    (billWeight t i.val) (stagePair 0)

theorem rootUnits_eq (F : FittedLoad) (t : Fin 28) (i : Fin 3)
    (tags : ℕ → ℕ → ℕ) (hits : ℕ → ℕ)
    (saved : FitMenu.CacheThrough (Event.width i) (t.val+1) (F.base i) F.last tags 5)
    (ok : checkRootHits (FitMenu.liveStep (Event.width i) 1 (t.val+1)
      (F.base i 6) (FitMenu.cached (F.base i) tags 5)) hits = true) :
    ((F.inputs t).bill t 0 i.val).2 = rootUnits t i (F.base i 6) hits := by
  have num := FitMenu.root_of_predecessor (Event.width i) (t.val+1) (F.base i)
    F.last _ hits (saved.exact 5 le_rfl) ok
  simp only [TicketInputs.bill, autoBill, TicketInputs.ratio, dif_pos i.isLt,
    ticketRatio, if_neg (by decide : (0 : ℕ) ≠ 7), if_pos rfl, ↓reduceIte]
  change leastUnit (ticketRoot (Event.width i) (t.val+1)
    (FitMenu.chain (Event.width i) (t.val+1) (F.base i) F.last 6),
    (Event.width i)^(t.val+1) * advanceUnit (Event.width i) 0 (t.val+1) (H (t.val+1)))
    (billWeight t i.val) (stagePair 0) = _
  rw [num] <;> rfl

#print axioms rootUnits_eq
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

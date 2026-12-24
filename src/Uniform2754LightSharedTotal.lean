import Uniform2754LightSharedRow
import Uniform2754LightRootTables
import Uniform2754LightCompactTotal

/-! UNTESTED. Keep full tables only through index four. Each width
then needs 96 shared entries, 48 more for row one and 24 for the root. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace FittedLoad

structure SharedTail (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (i : Fin 3) : Prop where
  saved : FitMenu.CacheThrough (Event.width i) (t.val+1) (F.base i) F.last (tags i) 4
  core : FitMenu.checkTwoTags (FitMenu.liveStep (Event.width i) 2 (t.val+1)
    (F.base i 5) (FitMenu.cached (F.base i) (tags i) 4)) (slots i) = true
  more : FitMenu.checkExtra (FitMenu.liveStep (Event.width i) 2 (t.val+1)
    (F.base i 5) (FitMenu.cached (F.base i) (tags i) 4)) (extra i) = true
  root : checkRootHits (FitMenu.liveStep (Event.width i) 1 (t.val+1)
    (F.base i 6) (FitMenu.twoTagMenu (F.base i 5) (slots i))) (hits i) = true

def sharedUnits (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (b : ℕ) (i : Fin 3) :=
  if b = 1 then ((F.sharedInputs t slots extra).bill t 1 i.val).2
  else F.compactUnits t tags hits b i

theorem sharedTotal_eq (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (ok : ∀ i, F.SharedTail t tags slots extra hits i) :
    (F.inputs t).total t = ((List.range 24).map fun j =>
      F.sharedUnits t tags slots extra hits (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum := by
  have row (b : ℕ) (i : Fin 3) : ((F.inputs t).bill t b i.val).2 =
      F.sharedUnits t tags slots extra hits b i := by
    have prev := (ok i).saved.exact 4 le_rfl
    unfold sharedUnits
    split
    · subst b
      exact congrArg Prod.snd (shared_bill_one F t i slots extra _ prev (ok i).core (ok i).more)
    · rename_i one
      unfold compactUnits
      split
      · subst b
        have num := FitMenu.root_of_two_tables (Event.width i) (t.val+1) (F.base i) F.last
          _ (slots i) (hits i) prev (ok i).core (ok i).root
        simp only [TicketInputs.bill, autoBill, TicketInputs.ratio, dif_pos i.isLt,
          ticketRatio, if_neg (by decide : (0 : ℕ) ≠ 7), if_pos rfl, ↓reduceIte]
        change leastUnit (ticketRoot (Event.width i) (t.val+1)
          (FitMenu.chain (Event.width i) (t.val+1) (F.base i) F.last 6),
          (Event.width i)^(t.val+1) * advanceUnit (Event.width i) 0 (t.val+1) (H (t.val+1)))
          (billWeight t i.val) (stagePair 0) = _
        rw [num] <;> rfl
      · rename_i zero
        refine congrArg Prod.snd (bill_eq_of_cached_prefix F t tags b i ?_)
        intro _
        exact ⟨(ok i).saved.last, fun m hm => (ok i).saved.next m (by omega)⟩
  unfold TicketInputs.total
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact row (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩

#print axioms sharedTotal_eq
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

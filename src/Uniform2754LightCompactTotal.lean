import Uniform2754LightRootUnits
import Uniform2754LightCachedRow

/-! UNTESTED. A single five-step prefix per width covers every
nonroot row. The three root tables contain 72 hits in total. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace FittedLoad

def compactUnits (F : FittedLoad) (t : Fin 28) (tags : Tags) (hits : Fin 3 → ℕ → ℕ)
    (b : ℕ) (i : Fin 3) :=
  if b = 0 then rootUnits t i (F.base i 6) (hits i)
  else ((F.cachedInputs t tags).bill t b i.val).2

theorem compactTotal_eq (F : FittedLoad) (t : Fin 28) (tags : Tags) (hits : Fin 3 → ℕ → ℕ)
    (saved : ∀ i, FitMenu.CacheThrough (Event.width i) (t.val+1) (F.base i) F.last (tags i) 5)
    (ok : ∀ i, checkRootHits (FitMenu.liveStep (Event.width i) 1 (t.val+1)
      (F.base i 6) (FitMenu.cached (F.base i) (tags i) 5)) (hits i) = true) :
    (F.inputs t).total t = ((List.range 24).map fun j =>
      F.compactUnits t tags hits (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum := by
  have row (b : ℕ) (i : Fin 3) :
      ((F.inputs t).bill t b i.val).2 = F.compactUnits t tags hits b i := by
    unfold compactUnits
    split
    · subst b
      exact rootUnits_eq F t i (tags i) (hits i) (saved i) (ok i)
    · rename_i hb
      refine congrArg Prod.snd (bill_eq_of_cached_prefix F t tags b i ?_)
      intro _
      exact ⟨(saved i).last, fun m hm => (saved i).next m (by omega)⟩
  unfold TicketInputs.total
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact row (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩

#print axioms compactTotal_eq
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

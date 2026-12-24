import Uniform2754LightRootWitness
import Uniform2754LightMarkedWitness

/-! UNTESTED. The first-source charge needs no menu. Interior rows
use marked tables and the root uses the two short successor tables. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def splitRow (F : FittedLoad) (t : Fin 28) (i : Fin 3) (b cap : ℕ) : Prop :=
  if b = 0 then Nonempty (F.RootWitness t i cap)
  else if b = 7 then
    ∃ v : ℕ → ℕ → ℕ,
      (∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
        prefixTile (t.val+1) ((F.inputs t).ordinary i 6) ((F.inputs t).wild i 6)
          F.first k x ≤ v k x) ∧
      rowOk (tileTotal (t.val+1) v, 2^(192+144)) (billWeight t i.val) (stagePair 7) cap = true
  else Nonempty (F.MarkedWitness t i b cap)

theorem splitRow_bound {F : FittedLoad} {t : Fin 28} {i : Fin 3} {b cap : ℕ}
    (hb : b < 8) (ok : F.splitRow t i b cap) : ((F.inputs t).bill t b i.val).2 ≤ cap := by
  unfold splitRow at ok
  split at ok
  · subst b
    obtain ⟨root⟩ := ok
    exact root.bound
  · rename_i nz
    split at ok
    · subst b
      obtain ⟨v, tiles, units⟩ := ok
      refine TicketInputs.bill_le_of_tiles _ t i 7 (by decide) v cap ?_ ?_
      · simp only [if_pos rfl, ↓reduceIte]
        exact tiles
      · rw [TicketInputs.ratio, dif_pos i.isLt]
        exact units
    · rename_i last
      obtain ⟨mark⟩ := ok
      exact mark.bound (by omega) (by omega)

#print axioms splitRow_bound
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

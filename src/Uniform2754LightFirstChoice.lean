import Uniform2754LightPaidTile
import Uniform2754LightFirstPriceTile

/-! UNTESTED. Dense tiles omit the prefix count tests. Sparse tiles
skip source evaluation when all three counts are zero. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad

def FirstChoice (A : BankLoad) (t : Fin 28) (cache : Window → ℕ) (k x : ℕ) : Prop :=
  ∃ d, A.firstPriceTile t d cache k x = true ∨
    ((({ A with depth := d } : BankLoad).load t).inputs t).paidTile
      (t.val+1) cache k x = true

theorem FirstChoice.paid {A : BankLoad} {t : Fin 28} {cache : Window → ℕ} {k x : ℕ}
    (ok : A.FirstChoice t cache k x) :
    ((A.load t).inputs t).paidTile (t.val+1) cache k x = true := by
  obtain ⟨d, dense | sparse⟩ := ok
  · unfold firstPriceTile at dense
    rw [load_depth] at dense
    simp only [TicketInputs.paidTile, List.all_eq_true, List.mem_range] at dense ⊢
    intro y hy z hz a ha b hb c hc
    split
    · rfl
    · exact dense y hy z hz a ha b hb c hc
  · rwa [load_depth] at sparse

#print axioms FirstChoice.paid
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

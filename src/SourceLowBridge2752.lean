import SourceFinalCheck2752

/-! Exact `FinalAssembly2752` (`LowInputs.rows` and `LowInputs.terminal`) bridge from per-load
`finalRow` certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Radius.Reuse.Later.Walk2752 (naturalDeck)
open Radius.Reuse.Later.Walk2752.Source2752 (FixedUnit)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000

theorem finalCertificate_of_rows (h : ∀ t : Fin 28, finalRow t = true) :
    finalCertificate = true := by
  rw [finalCertificate, List.all_eq_true]
  intro t _
  exact h t

theorem low_rows_of_final (h : finalCertificate = true) : CommonPairRows :=
  fun t ht => ((final_sound h).1 t ht).trans (direct_budget t)

theorem low_terminal_of_final (h : finalCertificate = true) :
    dutyPrice (Radius.naturalDeck gridUnit) ≤ 117578906 / 10^6 :=
  source_walk (FixedUnit.receipts firstLimit (final_sound h).2 (fun t _ => first_budget t))

#print axioms finalCertificate_of_rows
#print axioms low_rows_of_final
#print axioms low_terminal_of_final
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752

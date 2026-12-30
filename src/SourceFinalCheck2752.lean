import SourceRankPrice2752

/-! SourceLean2752.md, Final certificate interface. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
open Radius.Reuse.Later.Walk2752
open Radius.Reuse.Later.Walk2752.Source2752
open Terminal (sixRows tables)
open RetainPacked2752.Content (shiftUnion shiftUnion_eq)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000

open RetainPacked2752.LaneFold (laneUnion laneUnion_eq)

open RetainPacked2752 RetainPacked2752.Content RetainPacked2752.Pool
open RetainBatch2752 (value)

def finalUnion (q : Nat) (ledger : List (List Nat)) (T : Tables)
    (w : Fin 3 → Nat) (s : Fin 3 → Config) :=
  let F := LaneFold.combinedPrice q ledger T
  value (priceAt (unseen (F true))) (collectThree w (fun i => incomingSeven (s i))) +
    value (priceAt (F false)) (collectThree w (fun i => adaptiveSeven (s i)))

theorem finalUnion_eq (q : Nat) (ledger : List (List Nat)) (T : Tables)
    (w : Fin 3 → Nat) (s : Fin 3 → Config) :
    finalUnion q ledger T w s = scanUnion q ledger T w s := by
  simp only [finalUnion, scanUnion, LaneFold.combinedPrice_eq]

#print axioms finalUnion_eq

def finalWidths (t : Fin 28) :=
  SourceTriple2752.check (firstLimit t 0) (firstLimit t 1) (firstLimit t 2)
    (finalUnion (t.val+1) sixRows (tables (t.val+1)) (protectedWeights (threeBase t))
      (setup (sourceCuts t) t))

def finalRow (t : Fin 28) : Bool :=
  (if 3 ≤ t.val+1 then decide (zeroNat t * 2^512 ≤ directLimit t * directDen t) else true) &&
  (if 6 ≤ t.val+1 then finalWidths t else true)

def finalCertificate := (List.finRange 28).all finalRow

theorem final_eq : finalCertificate = scanCertificate := by
  have h : finalRow = scanRow := by
    funext t
    simp only [finalRow, finalWidths, finalUnion_eq, scanRow, scanWidths]
  rw [finalCertificate, h, scanCertificate]

theorem final_sound (h : finalCertificate = true) : DirectNumerators ∧ WalkNumerators :=
  scan_sound (final_eq.symm.trans h)

#print axioms final_eq
#print axioms final_sound

open Finset Contacts Cover Batch Paths
open PhysicalSum.ChainRim.PackedRow.MenuDP

theorem split_check (xs : List (Fin 28)) (n : Nat) :
    xs.all finalRow = true ↔
      (xs.take n).all finalRow = true ∧ (xs.drop n).all finalRow = true := by
  rw [← Bool.and_eq_true, ← List.all_append, List.take_append_drop]
#print axioms split_check

theorem retain_final (h : finalCertificate = true) :
    (∑ i : Fin 26, retainedAt i) ≤ 1136 + 123/1000 :=
  retain_of_numerators (final_sound h).1 (final_sound h).2

#print axioms retain_final

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752

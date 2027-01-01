import SourceCentral2752
import SourceWideRun2752

/-! SourceLean2752.md, Combining split rows in the all-load check. -/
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
open RetainPacked2752.WideRow
open RetainBatch2752 (value)

def wideSeven (s : Config) :=
  if s.u ≤ 64 ∧ s.q ≤ 28 then jointRun s 7 else runShift s 7

theorem wideSeven_eq (s : Config) (F : Price) :
    value (priceAt F) (wideSeven s) = value (priceAt F) (runShift s 7) := by
  unfold wideSeven
  split
  next h => exact jointRun_eq s h.1 h.2 7 (by decide) F
  next => rfl

def wideUnion (q : Nat) (ledger : List (List Nat)) (T : Tables)
    (w : Fin 3 → Nat) (s : Fin 3 → Config) :=
  let F := lastPrice 16 q (LaneFold.shortLanes q ledger T)
  value (priceAt (unseen (F true))) (unionThree w (fun i => incomingSeven (s i))) +
    value (priceAt (F false)) (unionThree w (fun i => wideSeven (s i)))

theorem wideUnion_eq (q : Nat) (ledger : List (List Nat)) (T : Tables)
    (w : Fin 3 → Nat) (s : Fin 3 → Config) :
    wideUnion q ledger T w s = laneUnion q ledger T w s := by
  simp only [wideUnion, laneUnion, unionThree_eq, wideSeven_eq]

#print axioms wideSeven_eq
#print axioms wideUnion_eq

def wideWidths (t : Fin 28) :=
  SourceTriple2752.check (firstLimit t 0) (firstLimit t 1) (firstLimit t 2)
    (wideUnion (t.val+1) sixRows (tables (t.val+1)) (protectedWeights (threeBase t))
      (setup (sourceCuts t) t))

def wideRow (t : Fin 28) : Bool :=
  (if 3 ≤ t.val+1 then decide (fusedNat t * 2^512 ≤ directLimit t * directDen t) else true) &&
  (if 6 ≤ t.val+1 then wideWidths t else true)

def wideCertificate := (List.finRange 28).all wideRow

theorem wide_eq : wideCertificate = centralCertificate := by
  have h : wideRow = centralRow := by
    funext t
    simp only [wideRow, centralRow, wideWidths, wideUnion_eq, centralWidths]
  rw [wideCertificate, h, centralCertificate]

theorem wide_sound (h : wideCertificate = true) : DirectNumerators ∧ WalkNumerators :=
  central_sound (wide_eq.symm.trans h)

#print axioms wide_eq
#print axioms wide_sound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752

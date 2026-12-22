import Uniform2754IncompleteD1PaidBill
import Uniform2754IncompleteD1Schedule
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

def atCell (book : hasPrices) (a : Schedule) (i : Fin 28) (j : Fin 44) (k : Fin 3) :=
  a.bill book (moments j k i) (i.val+1) (j.val+1) (Layout.minAge k (j.val+1)) i.isLt

def cellCost (book : hasPrices) (a : Schedule) (i : Fin 28) (j : Fin 44) (k : Fin 3) : ℚ :=
  Load.commonPrice k i * (Load.unitCap k *
    ((2 * ∑ s ∈ range (gapLimit (i.val+1) (j.val+1+11)),
      (atCell book a i j k).atLength (moments j k i) (s+1) : ℚ≥0) : ℚ)) * 10^6

def Covered (book : hasPrices) (i : Fin 28) (j : Fin 44) (k : Fin 3) :=
  ∃ a : Schedule, cellCost book a i j k ≤ (_root_.Uniform2754.D1.cells i j k : ℚ) / 10^8

theorem invoice (book : hasPrices)
    (ok : ∀ (i : Fin 28) (j : Fin 44) (k : Fin 3), inRange j → 4 ≤ i.val+1 →
      Covered book i j k) : totalCost gapRows ≤ 50813 / 100 := by
  let fallback : Schedule :=
    ⟨fun _ => false,fun _ _ _ => 0,fun _ => 0,fun _ => 1,fun _ => 1,fun _ _ => 1⟩
  let a := fun (i : Fin 28) (j : Fin 44) (k : Fin 3) =>
    if h : inRange j ∧ 4 ≤ i.val+1 then (ok i j k h.1 h.2).choose else fallback
  apply paidBills (fun j k i => atCell book (a i j k) i j k)
  intro i j k hj hi
  change cellCost book (a i j k) i j k ≤ _
  unfold a
  rw [dif_pos (And.intro hj hi)]
  exact (ok i j k hj hi).choose_spec

#print axioms invoice
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

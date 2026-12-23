import Uniform2754IncompleteD1PackedSlice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
open _root_.Uniform2754.D1.Fresh (foldNat)
set_option Elab.async false
set_option exponentiation.threshold 4096

abbrev SlicePart := List ℕ × ℕ

def partRows (r : Row) (c : ℕ) (p : SlicePart) :=
  p.1.flatMap (seedEntry r c)

def partOK (r : Row) (w b c : ℕ) (p : SlicePart) :=
  let xs := partRows r c p
  let ys := runRows r w (r.last-3) xs
  runReady r w b (r.last-3) xs && decide (binMass w ys < 2^384) &&
    (binWord w ys == p.2)

def partsOK (r : Row) (w b c : ℕ) (ps : List SlicePart) :=
  (ps.flatMap Prod.fst == List.range (r.lanes+1)) && ps.all (partOK r w b c)

def partPayment (z : ℕ × ℕ) (p : SlicePart) := digit 384 (binIndex z) p.2

def partsPrice (r : Row) (data : ℕ → List SlicePart) (z : ℕ × ℕ) :=
  ceilDiv (foldNat (fun c => ((data c).map (partPayment z)).sum) (r.lanes+1)) r.lanes.factorial

theorem partRowsEq {r : Row} {w b c : ℕ} {ps : List SlicePart}
    (ok : partsOK r w b c ps = true) :
    ps.flatMap (partRows r c) = sliceRows r c := by
  simp only [partsOK,Bool.and_eq_true,beq_iff_eq] at ok
  rw [sliceRows,←ok.1,List.flatMap_assoc]
  rfl

#print axioms partRowsEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

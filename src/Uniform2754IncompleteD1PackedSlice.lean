import Uniform2754IncompleteD1PackedBins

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

def sliceRows (r : Row) (c : ℕ) :=
  (List.range (r.lanes+1)).flatMap (seedEntry r c)

def sliceOut (r : Row) (w c : ℕ) :=
  runRows r w (r.last-3) (sliceRows r c)

def sliceOK (r : Row) (w b c data : ℕ) :=
  let ys := sliceOut r w c
  runReady r w b (r.last-3) (sliceRows r c) &&
    decide (binMass w ys < 2^384) && (binWord w ys == data)

def slicedPrice (r : Row) (data : ℕ → ℕ) (z : ℕ × ℕ) :=
  ceilDiv (foldNat (fun c => digit 384 (binIndex z) (data c)) (r.lanes+1)) r.lanes.factorial

theorem sliceField {r : Row} {w b c data : ℕ} (ok : sliceOK r w b c data = true)
    (z : ℕ × ℕ) :
    binTotal w (binIndex z) (sliceOut r w c) = digit 384 (binIndex z) data := by
  simp only [sliceOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  rw [←ok.2,binWordEq _ _ ok.1.2]

#print axioms sliceField
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

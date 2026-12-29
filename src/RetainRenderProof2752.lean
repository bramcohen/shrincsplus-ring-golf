import RetainRender2752
import RetainPackedRowsProof2752
import RetainTransitionProof2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

namespace Sweep
open RetainBatch2752 (Vec bundle_eq)
open RetainPacked2752 (emitVec rowKey fitsVec fitsVec_le)

def vectorPrice (u b q : ℕ) (F : RetainPacked2752.Price) (a : RetainPacked2752.Row) (e : ℕ) :=
  if a.k+a.x+a.n ≤ q then
    groupPrice u b q (unpackPrice F) (groupAt q (restore a.window) a.inc a.seen a.n e)
  else 0

theorem normalizeKey (q : ℕ) (w : Window) (i j : Bool) (n e : ℕ) :
    groupAt q (restore (rowKey q (packedState w) i j n).window) i j n e =
      groupAt q w i j n e := by
  simp only [groupAt, restore, RetainPacked2752.Row.window, rowKey, packedState]
  simp only [min_eq_left (min_le_right w.y (q-w.x-(w.k+n)))]
  by_cases h : min w.y (q-w.x-(w.k+n)) = 0
  · simp only [if_pos h]
  · simp only [if_neg h]
    exact congrArg (fun tag => (⟨w.k, w.x, w.tx, min w.y (q-w.x-(w.k+n)),
      tag, n, e, i, j⟩ : GroupKey)) (if_neg h : (if min w.y (q-w.x-(w.k+n)) = 0 then 0 else w.ty) = w.ty)

theorem vectorValue (u b q : ℕ) (F : RetainPacked2752.Price) (hb : b ≤ 7) (hq : q ≤ 28)
    (a : RetainPacked2752.Row) (V : Vec) :
    RetainBatch2752.value (RetainPacked2752.priceAt F) (emitVec u b q a V) =
      RetainBatch2752.dot (vectorPrice u b q F a) V (a.n+1) := by
  rw [RetainBatch2752.dot, packedAdd, addRange_eq]
  by_cases hw : a.k+a.x+a.n ≤ q
  · let w := restore a.window
    have single (M : Vec) (cap : ∀ e ≤ a.n, M e ≤ 2^590) :
        RetainBatch2752.value (RetainPacked2752.priceAt F) (RetainPacked2752.emitRow u b q a.n a.window a.inc a.seen M) =
          ∑ e ∈ range (a.n+1), M e * vectorPrice u b q F a e := by
      rw [RetainPacked2752.emitRow_eq]
      simp only [vectorPrice, if_pos hw]
      exact rowCost_eq u b q a.n w a.inc a.seen M F hb hq hw cap
    rw [emitVec, if_pos hw]
    split
    · rename_i h
      exact single V (fun e he => fitsVec_le V _ _ h e (by omega))
    split
    · rename_i h
      rw [RetainPacked2752.emitSplit_eq]
      simp only [vectorPrice, if_pos hw]
      apply splitCost_eq u b q a.n w a.inc a.seen V F hb hq hw
      intro e he
      have l := fitsVec_le V _ _ h e (by omega)
      omega
    rw [RetainPacked2752.concat_eq, packedAdd, addRange_eq]
    refine sum_congr rfl fun e he => ?_
    have low : ∀ j ≤ a.n, RetainPacked2752.basis e j ≤ 2^590 := by
      intro j _
      unfold RetainPacked2752.basis
      split <;> norm_num
    rw [RetainBatch2752.scale_eq, single (RetainPacked2752.basis e) low]
    simp [RetainPacked2752.basis, ite_mul, he]
  · simp [emitVec, hw, vectorPrice, RetainBatch2752.value]

theorem render_eq (u b q : ℕ) (F : RetainPacked2752.Price) (hb : b ≤ 7) (hq : q ≤ 28)
    (xs : RetainBatch2752.Batch (RetainPacked2752.Row × ℕ)) :
    RetainBatch2752.value (RetainPacked2752.priceAt F) (RetainPacked2752.renderRows u b q xs) =
      RetainBatch2752.value (RetainBatch2752.cell (vectorPrice u b q F) (fun a => a.n+1)) xs :=
  bundle_eq _ _ _ _ _ _ _ (vectorValue u b q F hb hq)

end Sweep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752

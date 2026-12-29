import RetainTransitionProof2752
import RetainYoung2752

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

namespace Sweep
open RetainBatch2752

def markAt (w : RetainPacked2752.State) : Marked :=
  ⟨⟨w.k,w.x,w.y,w.z⟩,w.tx,w.ty,w.tz⟩

def toState (y : Marked) := packedState (Paired.Duty.start y)

theorem store_eq (f : ℕ → ℕ → ℕ) (z n : ℕ) :
    RetainPacked2752.store f z n = encodeFrom f z n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [RetainPacked2752.store, encodeFrom, ih, encodePair]

theorem oldStore_eq (q : ℕ) (W : Marked → ℕ) (y : Marked) :
    RetainPacked2752.oldStore q (fun w => W (markAt w)) (toState y) =
      encodeYoung q W y := by
  rw [RetainPacked2752.oldStore, store_eq]
  rfl

theorem newEntry_eq (u b q : ℕ) (W : Marked → ℕ) (y : Marked) :
    RetainPacked2752.newEntry q (toState y)
      (RetainPacked2752.youngWord u b q (fun w => W (markAt w)) (toState y)) =
      ⟨toState y, incoming q u b 14 y (encodeYoung q W y)⟩ := by
  rw [RetainPacked2752.youngWord, oldStore_eq]
  rfl

theorem youngList_eq (u b q : ℕ) (W : Marked → ℕ) (F : RetainPacked2752.Price) :
    RetainBatch2752.value (RetainPacked2752.freshPrice u b q F)
      (RetainPacked2752.youngList u b q (fun w => W (markAt w))) =
    RetainBatch2752.value (RetainPacked2752.freshPrice u b q F)
      (frontList q (fun y => ⟨toState y, incoming q u b 14 y (encodeYoung q W y)⟩)) := by
  simp only [← newEntry_eq, RetainPacked2752.youngList, frontList,
    RetainPacked2752.concat_eq, RetainPacked2752.keep_eq,
    RetainBatch2752.value, one_mul, add_zero]
  <;> rfl

def youngPlan (u q : ℕ) (W : ℕ → RetainPacked2752.State → ℕ) :=
  RetainPacked2752.directPlan u q (fun b => advanceUnit u b q 1)
    (fun b => RetainPacked2752.youngList u b q (W (b-1)))

theorem youngSound (D : Books) (i : Fin 3) (q e t : ℕ)
    (pos : ∀ b : Fin 11, 1 ≤ b.val → b.val ≤ 6 → 0 < advanceUnit (Event.width i) b.val q 1) :
    Sweep.Sound D i q e t observe (youngPlan (Event.width i) q
      (fun j w => prescribed D (Event.width i) q e t j (markAt w))) := by
  refine ⟨fun _ _ _ => rfl, pos, ?_⟩
  intro b _ _ F
  let u := Event.width i
  let W := prescribed D u q e t
  let xs := RetainBatch2752.replay (youngPlan u q (fun j w => W j (markAt w))) b.val
  change RetainBatch2752.value (observe (ordinaryStep u b.val q F)) xs +
    ingress D i q e t b F ≤ RetainBatch2752.value (RetainPacked2752.priceAt (packedPrice F))
      (RetainPacked2752.transition u b.val q xs
        (RetainPacked2752.youngList u b.val q (fun w => W (b.val-1) (markAt w))))
  rw [RetainPacked2752.transition_eq, ordinary_eq, youngList_eq u b.val q (W (b.val-1))]
  exact le_of_eq (congrArg (_ + ·) (supply_eq D i q e t b F).symm)

end Sweep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752

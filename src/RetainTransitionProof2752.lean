import RetainTransition2752
import RetainSweepProof2752
import RetainPackedBridge2752
import RetainMarked2752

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

def restore (x : RetainPacked2752.State) : Window :=
  ⟨x.k,x.x,x.y,x.z,x.tx,x.ty,x.tz⟩

def packedPrice (F : Cont) : RetainPacked2752.Price := fun i j x => F i j (restore x)

def observe (F : Cont) := RetainPacked2752.priceAt (packedPrice F)

theorem ordinary_eq (F : Cont) (u b q : ℕ) :
    RetainPacked2752.ordinaryPrice u b q (packedPrice F) = observe (ordinaryStep u b q F) := by
  funext x
  let w := restore x.2
  change RetainPacked2752.add (RetainPacked2752.cost 5 u b q (packedState w) x.1 true
    (RetainPacked2752.incoming u b q (packedState w)) (packedPrice F)) (q+1) =
    ordinaryStep u b q F x.1 true w
  rw [packedIncoming, packedAdd, addRange_eq]
  refine sum_congr rfl fun n _ => ?_
  rw [packedCost, evalCost_eq]
  rfl

def frontList (q : ℕ) (f : Marked → RetainPacked2752.Entry) :=
  RetainPacked2752.concat (fun k => RetainPacked2752.concat (fun x =>
    RetainPacked2752.concat (fun y => RetainPacked2752.concat (fun a =>
      RetainPacked2752.concat (fun b => [(f ⟨⟨k,x,y,0⟩,a,b,0⟩,1)])
        (min y 1+1)) (min x 1+1)) (q-k-x+1)) (q-k+1)) (q+1)

theorem frontList_eq (q : ℕ) (f : Marked → RetainPacked2752.Entry)
    (G : RetainPacked2752.Entry → ℕ) :
    RetainBatch2752.value G (frontList q f) = ∑ y ∈ (allMarked q).image young, G (f y) := by
  rw [← front_eq, ← evalMarked_eq q true (fun y => G (f y))]
  simp only [frontList, RetainPacked2752.concat_eq, packedAdd, RetainBatch2752.value,
    one_mul, add_zero, evalMarked, if_true, show min (0:ℕ) 1 = 0 from rfl,
    show ∀ f : ℕ → ℕ, addRange f 1 = f 0 from fun f => Nat.zero_add _]

def supply (D : Books) (i : Fin 3) (q e t b : ℕ) :=
  let u := Event.width i
  let V := encodeYoung q (prescribed D u q e t (b-1))
  frontList q fun y => ⟨packedState (Paired.Duty.start y), incoming q u b 14 y (V y)⟩

theorem supply_eq (D : Books) (i : Fin 3) (q e t : ℕ) (b : Fin 11) (F : Cont) :
    RetainBatch2752.value (RetainPacked2752.freshPrice (Event.width i) b.val q (packedPrice F))
      (supply D i q e t b.val) = ingress D i q e t b F := by
  simp only [supply, frontList_eq, RetainPacked2752.freshPrice, packedAdd, addRange_eq,
    packedCost, evalCost_eq, ingress]
  <;> rfl

def reference (D : Books) (i : Fin 3) (q e t : ℕ) :=
  RetainPacked2752.directPlan (Event.width i) q (fun b => advanceUnit (Event.width i) b q 1)
    (supply D i q e t)

theorem referenceSound (D : Books) (i : Fin 3) (q e t : ℕ)
    (pos : ∀ b : Fin 11, 1 ≤ b.val → b.val ≤ 6 → 0 < advanceUnit (Event.width i) b.val q 1) :
    Sweep.Sound D i q e t observe (reference D i q e t) := by
  refine ⟨fun _ _ _ => rfl, pos, ?_⟩
  intro b _ _ F
  let xs := RetainBatch2752.replay (reference D i q e t) b.val
  change RetainBatch2752.value (observe (ordinaryStep (Event.width i) b.val q F)) xs +
    ingress D i q e t b F ≤ RetainBatch2752.value (RetainPacked2752.priceAt (packedPrice F))
      (RetainPacked2752.transition (Event.width i) b.val q xs (supply D i q e t b.val))
  rw [RetainPacked2752.transition_eq, ordinary_eq, supply_eq]

end Sweep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752

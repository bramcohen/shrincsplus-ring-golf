import RetainPackedWalk2752
import RetainWalkEval2752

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

def packedState (w : Window) : RetainPacked2752.State :=
  ⟨w.k,w.x,w.y,w.z,w.tx,w.ty,w.tz⟩

def unpackPrice (F : RetainPacked2752.Price) : Paired.Duty.Numeric.Kernel :=
  fun i j w => F i j (packedState w)

theorem packedAdd (f : ℕ → ℕ) (n : ℕ) : RetainPacked2752.add f n = addRange f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [RetainPacked2752.add, addRange, ih]

theorem packedWiden (x n : ℕ) : RetainPacked2752.widen x n = widenRow 1363 x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [RetainPacked2752.widen, widenRow, ih]
    rfl

theorem packedNarrow (u b k e l : ℕ) (i j h : Bool) (t : Fin 4) :
    RetainPacked2752.narrow u b k e l i j h t = quickLane u b k e l i j h t 1363 := by
  simp only [RetainPacked2752.narrow, packedWiden, quickLane]
  rfl

theorem packedBroad (u b e l : ℕ) (i j h : Bool) (t : ℕ) :
    RetainPacked2752.matrix true u b e l i j h t =
      broadMatrix u b e l (2^1363) 1 0 i j h t := rfl

theorem packedBill (C u b q k : ℕ) (i j : Bool) (M : ℕ → ℕ) (n : ℕ) (h : Bool) (t : Fin 4) :
    RetainPacked2752.bill C u b q k i j M n h t = evalBill C u b q k i j M n h t := by
  simp only [RetainPacked2752.bill, packedAdd, packedNarrow, packedBroad, evalBill]
  rfl

theorem packedMass (w : Window) (u b q E L : ℕ) :
    RetainPacked2752.blockMass (packedState w) u b q E L =
      Paired.Duty.RefinedGate.integerBlock w u b q E L := by
  simp only [RetainPacked2752.blockMass, packedState, Paired.Duty.RefinedGate.integerBlock,
    blockProduct, Paired.Duty.erased, Paired.rateUnit]
  rfl

theorem packedIncoming (u b q : ℕ) (w : Window) :
    RetainPacked2752.incoming u b q (packedState w) = incomingWord u b q w := by
  have digit (R z r : ℕ) : z / R^r % R = _root_.Alias29.Radix.unpack R z r := by
    induction r generalizing z with
    | zero => simp [_root_.Alias29.Radix.unpack]
    | succ r ih =>
      rw [_root_.Alias29.Radix.unpack, ← ih, Nat.div_div_eq_div_mul, pow_succ']
  funext r
  simp only [RetainPacked2752.incoming, packedMass, digit, incomingWord,
    Paired.Duty.RefinedGate.capCode, Paired.Duty.RefinedGate.capBase]

theorem packedApply (f : RetainPacked2752.State → ℕ) (v : RetainPacked2752.State) :
    RetainPacked2752.applyState f v = f v := by
  have val (n : ℕ) (g : ℕ → ℕ) : RetainPacked2752.withNat n g = g n := by
    cases n <;> rfl
  simp only [RetainPacked2752.applyState, val]

theorem packedTag (q c : ℕ) (w : Window) (F : RetainPacked2752.State → ℕ)
    (t : Fin 4) (A : ℕ) :
    RetainPacked2752.tagCost q c (packedState w) F t A =
      evalTag q c w (fun v => F (packedState v)) t A := by
  simp only [RetainPacked2752.tagCost, evalTag, packedApply, packedAdd, applyWindow_eq]
  rfl

theorem packedCost (C u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F : RetainPacked2752.Price) (n : ℕ) :
    RetainPacked2752.cost C u b q (packedState w) i j M F n =
      evalCost C u b q w i j M (unpackPrice F) n := by
  simp only [RetainPacked2752.cost, packedTag, packedBill, evalCost]
  rfl

theorem packedRoll (C u q : ℕ) (F : RetainPacked2752.Price) (m : ℕ) :
    unpackPrice (RetainPacked2752.roll C u q F m) = evalWalk C u q (unpackPrice F) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext i j w
    conv_lhs => unfold unpackPrice
    simp only [RetainPacked2752.roll, packedAdd, addRange_eq, packedIncoming, packedCost,
      evalWalk, ih]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752

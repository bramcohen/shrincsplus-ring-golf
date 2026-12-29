import Uniform2754ChainRadiusProofJointShiftLightTotal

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

/-- Sum the four terminal positions before the backward walk. The terminal
fees within each position have already been rounded. -/
def positions (F : Fin 4 → Paired.Duty.Numeric.Kernel) : Paired.Duty.Numeric.Kernel :=
  fun i j w => ∑ d, F d i j w

theorem vectorPositions (C u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F : Fin 4 → Paired.Duty.Numeric.Kernel) (n : ℕ) :
    (∑ d, vectorCost C u b q w i j M (F d) n) =
      vectorCost C u b q w i j M (positions F) n := by
  by_cases h : w.k+w.x+n ≤ q
  · simp only [vectorCost, if_pos h]
    rw [← Finset.mul_sum]
    apply congrArg ((den u b)^(q-n) * (16*radix b)^(q-(w.k+n)) * ·)
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum]
    rfl
  · simp only [vectorCost, if_neg h, sum_const_zero]

theorem walkPositions (C u q : ℕ) (F : Fin 4 → Paired.Duty.Numeric.Kernel) (m : ℕ) :
    positions (fun d => walk C u q (F d) m) = walk C u q (positions F) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext i j w
    simp only [walk, ← ih]
    conv_lhs => unfold positions
    rw [sum_comm]
    exact sum_congr rfl fun n _ => vectorPositions _ _ _ _ _ _ _ _
      (fun d => walk C u q (F d) m) n

def terminal (R : ℕ) (i : Fin 3) (q : ℕ) (offset : Bool) : Paired.Duty.Numeric.Kernel :=
  positions fun d h _ w => fast 5 R i q d h offset w

def stageTotal (R : ℕ) (i : Fin 3) (q : ℕ) (b : Fin 11) (V : Marked → ℕ) :=
  let u := Event.width i
  let G := walk 5 u q (terminal R i q false) (7-(b.val+1))
  ∑ y ∈ (allMarked q).image young, ∑ n ∈ range (q+1),
    vectorCost 5 u b.val q (Paired.Duty.start y) false false (incoming q u b.val 14 y (V y)) G n

theorem stagePositions (R : ℕ) (i : Fin 3) (q : ℕ) (b : Fin 11) (V : Marked → ℕ) :
    (∑ d, finalStage R i q d b V) = stageTotal R i q b V := by
  let F : Fin 4 → Paired.Duty.Numeric.Kernel := fun d h _ w => fast 5 R i q d h false w
  simp only [finalStage, stageTotal]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [vectorPositions _ _ _ _ _ _ _ _
    (fun d => walk 5 (Event.width i) q (F d) (7-(b.val+1))) n, walkPositions]
  rfl

def numerator (D : Books) (R : ℕ) (i : Fin 3) (q e t p : ℕ) :=
  if p = 0 then
    ∑ s ∈ allMarked q, prescribed D (Event.width i) q e t 6 s *
      terminal R i q true false false (Paired.Duty.start s)
  else
    let b : Fin 11 := ⟨7-p, by omega⟩
    stageTotal R i q b (encodeYoung q (prescribed D (Event.width i) q e t (b.val-1)))

def divisor (R : ℕ) (i : Fin 3) (q p : ℕ) :=
  2^192 * deckUnit R i q ⟨7-p, by omega⟩

theorem ticketPositions (D : Books) (R : ℕ) (i : Fin 3) (q e t p : ℕ) (hp : p < 7) :
    (∑ d, finalTicket D R i q e t d p) =
      (numerator D R i q e t p : ℚ) / (divisor R i q p : ℚ) := by
  have h7 : p ≠ 7 := by omega
  by_cases h : p = 0
  · subst p
    simp only [finalTicket, if_neg h7, eq_self_iff_true, if_true, numerator, divisor, terminal, positions]
    rw [← Finset.sum_div, ← Nat.cast_sum]
    simp only [Finset.mul_sum]
    rw [sum_comm]
    <;> rfl
  · simp only [finalTicket, if_neg h7, if_neg h, numerator, divisor, ← stagePositions,
      Nat.cast_sum, Finset.sum_div]

theorem subtotalPositions (D : Books) (S : Thresholds) (t : Fin 28) (p : ℕ)
    (ht : 2 < t.val+1) (hp : p < 7) :
    subtotal D S t p =
      (∑ i : Fin 3, Load.commonPrice i t * (Load.unitCap i *
        ((numerator D gridUnit i (t.val+1) (S i t).1 (S i t).2 p : ℚ) /
          (divisor gridUnit i (t.val+1) p : ℚ)))) * 10^6 := by
  unfold subtotal
  rw [if_neg (Nat.not_le.mpr ht)]
  refine congrArg (· * (10:ℚ)^6) (sum_congr rfl fun i _ => ?_)
  rw [← Finset.mul_sum, ticketPositions _ _ _ _ _ _ _ hp]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752

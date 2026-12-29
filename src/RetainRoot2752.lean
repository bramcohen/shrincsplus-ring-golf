import Uniform2754ChainRadiusProofJointShiftLightTotal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open _root_.Alias29
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

private theorem freeBlocked (u k : ℕ) (n : Bool → ℕ) (v : Bool) (R : ℕ)
    (m : PairLite.Mask) (hm : m 0 = true) :
    PairLite.freeAt u 1 k n v R m = 0 := by
  have low : decide (0 < PairLite.starts u 1) = true := by
    by_cases hu : u = 16 <;> by_cases hv : u = 32 <;> simp [PairLite.starts, hu, hv]
  have off (x : ℕ) : PairLite.reserve true true 1 x = 0 := rfl
  simp only [PairLite.freeAt, PairLite.calcTerm, hm, low, off, zero_mul, mul_zero]

private theorem modeBlocked (u e l R T L : ℕ) (h : Bool) (t : ℕ) :
    modeMatrix u 1 e l R T L true true h t = 0 := by
  have dead (a c r : Bool) (n : Bool → ℕ) :
      modeQuote u 1 n R T L true true a c r h t = 0 := by
    let m : PairLite.Mask := fun j => if j.val=0 then true else if j.val=1 then a else if j.val=2 then c else r
    have z (v : Bool) (d : PairLite.Mask) : PairLite.gathered u 1 n v R T L m d = 0 := by
      rw [PairLite.gathered, freeBlocked _ _ _ _ _ _ (show m 0 = true from rfl), if_pos rfl]
    dsimp only [m] at z
    simp only [modeQuote, z, mul_zero, zero_mul, Nat.sub_self, add_zero, ite_self]
  simp only [modeMatrix, dead, add_zero]

private theorem broadBlocked (u e l R T L : ℕ) (h : Bool) (t : ℕ) :
    broadMatrix u 1 e l R T L true true h t = 0 := by
  have dead (a c r : Bool) (n : Bool → ℕ) :
      broadQuote u 1 n R T L true true a c r h t = 0 := by
    let m : PairLite.Mask := fun j => if j.val=0 then true else if j.val=1 then a else if j.val=2 then c else r
    have z (v : Bool) (L' : ℕ) :
        baseSum (fun k => PairLite.freeAt u 1 k n v R m) T L' = 0 := by
      induction L' with
      | zero => exact freeBlocked _ _ _ _ _ _ rfl
      | succ _ ih =>
        rw [baseSum, ih, freeBlocked _ _ _ _ _ _ (show m 0 = true from rfl), zero_mul, add_zero]
    dsimp only [m] at z
    simp only [broadQuote, z, mul_zero, zero_mul, Nat.sub_self, add_zero, ite_self]
  simp only [broadMatrix, dead, add_zero]

private theorem unpackZero (b n : ℕ) : _root_.Alias29.Radix.unpack b 0 n = 0 := by
  induction n with
  | zero => simp [_root_.Alias29.Radix.unpack]
  | succ _ ih => rw [_root_.Alias29.Radix.unpack, Nat.zero_div, ih]

private theorem secondWord (u k e l s : ℕ) (h : Bool) (t : Fin 4) :
    slicedWord 5 u 1 k e l s true true h t = 0 := by
  have block : blockAt (kindAt u 1) = 1 := by
    by_cases hu : u = 16 <;> by_cases hv : u = 32 <;> simp [kindAt, hu, hv] <;> rfl
  simp only [slicedWord,modeClass,block,modeBlocked,broadBlocked,unpackZero,ite_self]

private theorem secondPass (u q : ℕ) (w : Window) (G : Paired.Duty.Numeric.Kernel) :
    slicedPass 5 u 1 q w true true G = 0 := by
  simp only [slicedPass, slicedCost, slicedBill, secondWord, mul_zero, zero_mul,
    sum_const_zero, ite_self]

private theorem firstWord (u k s : ℕ) (t : Fin 4) :
    slicedWord 5 u 0 k 0 0 s false false false t = 0 := by
  have zero : ∀ v : Fin 4,
      modeClass 0 0 (2^512) (2^14848) 28 false false false v 0 = 0 := by decide +kernel
  have a : kindAt u 0 = 0 := rfl
  simp only [slicedWord, a, show 0+0 ≤ (5 : ℕ) by decide, if_true, Nat.sub_zero, zero, unpackZero]

private theorem entryOne (u q l E L : ℕ) :
    Paired.Duty.RefinedGate.integerBlock (Paired.Duty.start (origin l)) u 0 q E L = 1 := by
  change Paired.Duty.RefinedGate.integerBlock ⟨l,0,0,0,0,0,0⟩ u 0 q E L = 1
  simp [Paired.Duty.RefinedGate.integerBlock, blockProduct, Paired.Duty.erased,
    Paired.Duty.eraseThree, Paired.palette, Reentry.num]

private theorem initialBill (u q l n s : ℕ) (t : Fin 4) :
    slicedBill 5 u 0 q (Paired.Duty.start (origin l)) false false
      (incomingWord u 0 q (Paired.Duty.start (origin l))) n s false t = 0 := by
  unfold slicedBill
  apply sum_eq_zero
  intro e he
  by_cases hn : n = 0
  · have he' : e = 0 := by have := mem_range.mp he; omega
    subst n; subst e
    rw [Nat.sub_zero, firstWord, mul_zero]
  have pos : 0 < lane q n e := by
    unfold lane
    by_cases hz : e = 0
    · subst e
      rw [Nat.sub_zero]
      have : 0 < n := by omega
      positivity
    omega
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [hr]
  simp only [incomingWord, Paired.Duty.RefinedGate.capBase, Paired.Duty.RefinedGate.capCode,
    entryOne, _root_.Alias29.Radix.unpack, show (1 : ℕ)/(1+1) = 0 by decide,
    unpackZero, zero_mul]

theorem finalRoot_zero (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (l : ℕ)
    (hq : q ≤ 28) (hl : l ≤ q) : finalRoot R i q d l = 0 := by
  have hu : Event.width i ≤ 64 := by fin_cases i <;> decide +kernel
  have hv : valid (Paired.Duty.start (origin l)) q := by
    change l + 0 + 0 + 0 ≤ q
    omega
  unfold finalRoot
  rw [walkEq _ _ _ _ (by decide) hu hq _ _ _ _ hv, slicedRoll]
  unfold slicedPass
  apply sum_eq_zero
  intro n _
  unfold slicedCost
  split
  · refine mul_eq_zero.mpr (Or.inr ?_)
    apply sum_eq_zero
    intro s _
    apply sum_eq_zero
    intro h _
    apply sum_eq_zero
    intro t _
    cases h
    · rw [initialBill, zero_mul]
    · refine mul_eq_zero.mpr (Or.inr ?_)
      rw [slicedRoll]
      exact secondPass _ _ _ _
  · rfl

theorem rootSubtotal_zero (D : Books) (S : Thresholds) (t : Fin 28) :
    subtotal D S t 7 = 0 := by
  have hf (i : Fin 3) (d : Fin 4) : finalTicket D gridUnit i (t.val+1) (S i t).1 (S i t).2 d 7 = 0 := by
    rw [finalTicket,if_pos rfl]
    have zero : (∑ l ∈ range (t.val+1+1), (t.val+1).choose l *
        ((Event.width i-1)^(t.val+1-l) * finalRoot gridUnit i (t.val+1) d l)) = 0 := by
      apply sum_eq_zero
      intro l hl
      rw [finalRoot_zero _ _ _ _ _ (by omega) (Nat.le_of_lt_succ (mem_range.mp hl)),mul_zero,mul_zero]
    simp only [zero,Nat.cast_zero,zero_div]
  simp [subtotal,hf]

theorem subtotal_seven (D : Books) (S : Thresholds) (t : Fin 28) :
    (∑ p ∈ range 8, subtotal D S t p) = ∑ p ∈ range 7, subtotal D S t p := by
  rw [sum_range_succ, rootSubtotal_zero, add_zero]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752

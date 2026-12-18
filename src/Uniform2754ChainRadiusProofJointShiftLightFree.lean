import Uniform2754ChainRadiusProofJointShiftHybridWord
import Uniform2754ChainRadiusProofJointShiftUpperClass
import Uniform2754ChainRadiusProofJointShiftLightLink
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.Radix RapidRank
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 23000

def stretch (b R k : ℕ) :=
  let t := FastRows.cap b+1
  PairLite.center b R t t t t ^ k

theorem freeStretch (u b k : ℕ) (n : Bool → ℕ) (v : Bool) (R : ℕ) (m : Mask) :
    freeCode u b k n m v R = freeCode u b 0 n m v R * stretch b R k := by
  have pe (x y : ℕ) : PairLite.power x y = y^x := by
    by_cases h : x=0 <;> simp [PairLite.power,h]
  rw [←freeAtEq,←freeAtEq]
  simp only [PairLite.freeAt,PairLite.calcTerm,pe,pow_zero,one_mul,stretch]
  ac_rfl

theorem upperStretch (u b k : ℕ) (n : Bool → ℕ) (i j h : Bool) (t : Fin 4) (R : ℕ) :
    upperEval u b k n i j h t R = upperEval u b 0 n i j h t R * stretch b R k := by
  rw [upperEval,upperEval,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  split
  · dsimp only
    rw [freeStretch u b k,freeStretch u b k,portion,portion]
    split <;> rw [←Nat.sub_mul] <;> ring
  · simp

def quickUpper (u b k e l s : ℕ) (i j h : Bool) (t : Fin 4) :=
  let a := kindAt u b
  let b' := blockAt a
  let raw := broadMatrix (widthAt a) b' e l (2^768) 1 0 i j h t.val
  AgeWords.read 768 s (raw * stretch b' (2^768) k)

theorem quickRead (u b k e l s : ℕ) (hb : b ≤ 7) (hp : k+e+l ≤ 28)
    (hs : s ≤ k+e+l) (i j h : Bool) (t : Fin 4) :
    quickUpper u b k e l s i j h t = upperWord u b k (lanes e l) i j h t s := by
  have ha : (kindAt u b).val < 5 := by
    unfold kindAt
    split_ifs <;> first | decide | omega
  have hm : upperEval u b k (lanes e l) i j h t 1 < 2^768 := by
    simp only [upperEval,freeShare (RapidRank.chosen u b)]
    exact lt_of_le_of_lt (upperLimit (widthAt (kindAt u b)) (blockAt (kindAt u b)) k e l i j h t)
      (wideLimit _ _ _ (wideReady _ ha) k e l hp (by omega) i)
  rw [quickUpper]
  rw [_root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.natRead,
    broadMatrixEq,poly,sum_range_one,pow_zero,mul_one,←upperStretch]
  have eq : upperEval (widthAt (kindAt u b)) (blockAt (kindAt u b))
      k (lanes e l) i j h t (2^768) = upperEval u b k (lanes e l) i j h t (2^768) := by
    simp only [upperEval,freeShare (RapidRank.chosen u b)]
  rw [eq,←upperPoly]
  rw [←upperPoly] at hm
  exact polyExtract hm (by simp [populationSize,lanes];omega)
#print axioms quickRead
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric







open _root_.AgeWords


open Paired.RapidRank
def rawGroup (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (n : ℕ) (h : Bool) (t : Fin 4) (R : ℕ) :=
  (∑ e ∈ range (n+1), M (lane q n e) *
    broadMatrix u b e (n-e) R 1 0 i j h t.val) * Paired.Duty.Numeric.stretch b R w.k

theorem rawPoly (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (n : ℕ) (h : Bool) (t : Fin 4) (R : ℕ) :
    rawGroup u b q w i j M n h t R =
      poly (w.k+n+1) R (fun s => broadBill u b q w i j M n s h t) := by
  unfold rawGroup
  rw [sum_mul]
  simp only [poly,broadBill,sum_mul]
  rw [sum_comm (s:=range (w.k+n+1))]
  refine sum_congr rfl fun e he => ?_
  have ee : populationSize w.k (Paired.lanes e (n-e)) = w.k+n := by
    simp [populationSize,Paired.lanes]
    have := mem_range.mp he
    omega
  rw [mul_assoc,broadMatrixEq,poly,sum_range_one,pow_zero,mul_one,←upperStretch,←upperPoly,ee,poly,mul_sum]
  exact sum_congr rfl fun s _ => by rw [mul_assoc];rfl

theorem rawRead (C u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (n s : ℕ) (h : Bool) (t : Fin 4) (bits : ℕ)
    (hc : C ≤ 8) (hb : b ≤ 7) (hp : w.k+n ≤ 28) (hs : s ≤ w.k+n) (hn : C<n)
    (safe : rawGroup u b q w i j M n h t 1 < 2^bits) :
    AgeWords.read bits s (rawGroup u b q w i j M n h t (2^bits)) =
      slicedBill C u b q w i j M n s h t := by
  rw [natRead,slicedEq _ _ _ _ _ _ _ _ _ _ _ _ hc hb hp hs,if_neg (Nat.not_le.mpr hn)]
  rw [rawPoly] at safe ⊢
  exact polyExtract safe (by omega)
#print axioms rawRead
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

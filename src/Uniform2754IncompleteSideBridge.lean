import Uniform2754IncompleteSideIndex
import Uniform2754IncompletePrefixUnitTotal
import Uniform2754IncompleteSideList
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

namespace Backward
open _root_.Uniform2754.SideEval

def endId (z : Spot) := (intervals.right z).toNat

theorem indexTile (z : Spot) (hz : z ∈ slotsHere 1 11) (small : intervals.right z < 2048) :
    decode (endId z) = (z.1,z.2.toNat) ∧
    (_root_.Uniform2754.SideEval.start (endId z) : ℤ) = intervals.left z ∧ (endId z : ℤ) = intervals.right z := by
  obtain ⟨age,lo,hi⟩ := (slotsMem z).mp hz
  rw [one_mul] at hi
  have x : (z.2.toNat : ℤ) = z.2 := Int.toNat_of_nonneg lo
  have lim : z.2.toNat ≤ 2^z.1 := by
    unfold size at hi
    rw [←x] at hi
    exact_mod_cast hi
  have right : (_root_.Uniform2754.SideEval.endpoint z.1 z.2.toNat : ℤ) = intervals.right z := by
    simp only [intervals,Cover.R,show size 11 = 2048 by rfl] at small ⊢
    rw [min_eq_right (by omega)]
    unfold _root_.Uniform2754.SideEval.endpoint size
    push_cast
    rw [x,show 11-z.1-1 = 10-z.1 by omega]
  have eq : endId z = _root_.Uniform2754.SideEval.endpoint z.1 z.2.toNat := by
    unfold endId
    rw [←right,Int.toNat_natCast]
  have bound : _root_.Uniform2754.SideEval.endpoint z.1 z.2.toNat < 2048 := by omega
  obtain ⟨id,left⟩ := indexOK _ _ age lim bound
  rw [eq,left]
  refine ⟨id,?_,right⟩
  simp only [intervals,Cover.L,show 11-z.1-1 = 10-z.1 by omega]
  have nn : 0 ≤ size (10-z.1) := by unfold size; positivity
  by_cases zero : z.2 = 0
  · simp [zero,nn]
  have one : 1 ≤ 2*z.2.toNat := by omega
  rw [Nat.cast_mul,Nat.cast_sub one]
  push_cast
  rw [x,max_eq_right (mul_nonneg (by omega) nn)]
  rfl

theorem uniqueEnd {u v : Spot} (hu : u ∈ slotsHere 1 11) (hv : v ∈ slotsHere 1 11)
    (su : intervals.right u < 2048) (sv : intervals.right v < 2048)
    (eq : endId u = endId v) : u = v := by
  have a := (indexTile u hu su).1
  rw [eq,(indexTile v hv sv).1] at a
  have lo := ((slotsMem u).mp hu).2.1
  have hi := ((slotsMem v).mp hv).2.1
  have e := Prod.mk.inj a
  exact Prod.ext e.1.symm (by omega)

#print axioms uniqueEnd
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

namespace Backward
open _root_.Uniform2754.SideEval

def candidates (g y r a : ℕ) :=
  (slotsHere 1 11).filter fun z => (intervals.side y).reaches g r z ∧ (a:ℤ)-1 < intervals.left z

theorem permitted {g y r a : ℕ} (small : y < 2048)
    {z : Spot} (hz : z ∈ candidates g y r a) :
    r < endId z ∧ endId z ≤ y ∧ a ≤ _root_.Uniform2754.SideEval.start (endId z) ∧ _root_.Uniform2754.SideEval.start (endId z) ≤ r+g := by
  obtain ⟨mem,⟨⟨_,last⟩,reach,adv⟩,first⟩ := mem_filter.mp hz
  change intervals.right z ≤ (y:ℤ) at last
  change intervals.left z ≤ (r:ℤ)+g at reach
  change (r:ℤ) < intervals.right z at adv
  have eq := (indexTile z mem (by omega)).2
  omega

theorem cumulative (fee : ℕ → ℕ → ℕ) (g y scale r a : ℕ)
    (small : y < 2048) (lo : r < y) :
    (∑ z ∈ candidates g y r a,
      fee (endId z) (valueAt _root_.Uniform2754.SideEval.start fee g y scale (endId z) (r+g+1))) ≤
      valueAt _root_.Uniform2754.SideEval.start fee g y scale r a := by
  refine incoming _ _ _ _ _ _ _ _ _ lo ?_ (fun _ hz => permitted small hz)
  intro u hu v hv e
  obtain ⟨mu,⟨⟨_,su⟩,_⟩,_⟩ := mem_filter.mp hu
  obtain ⟨mv,⟨⟨_,sv⟩,_⟩,_⟩ := mem_filter.mp hv
  change intervals.right u ≤ (y:ℤ) at su
  change intervals.right v ≤ (y:ℤ) at sv
  exact uniqueEnd mu mv (by omega) (by omega) e

#print axioms cumulative
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

namespace Backward
open _root_.Uniform2754.SideEval

variable {price : Spot → ℚ} {fee : ℕ → ℕ → ℕ} {g y scale : ℕ}

def Prices (price : Spot → ℚ) (fee : ℕ → ℕ → ℕ) (y : ℕ) :=
  ∀ z ∈ slotsHere 1 11, intervals.right z ≤ (y:ℤ) →
    ∀ v : ℕ, price z * v ≤ (fee (endId z) v : ℚ)

theorem generatedBound (small : y < 2048) (pos : 0 < scale)
    (nn : ∀ z, 0 ≤ price z) (ok : Prices price fee y)
    (n r a : ℕ) (hi : r ≤ y) :
    sideReplay (intervals.side y) (slotsHere 1 11) g y price n ((a:ℤ)-1) r ≤
      (valueAt _root_.Uniform2754.SideEval.start fee g y scale r a : ℚ) / scale := by
  have hd : 0 < (scale:ℚ) := by exact_mod_cast pos
  have last (k) : valueAt _root_.Uniform2754.SideEval.start fee g y scale y k = scale := by
    simp [valueAt,stateAt,build,Row.read,tally]
  induction n generalizing r a with
  | zero =>
    rw [sideReplay]
    by_cases e : r = y
    · subst r
      simp [last,div_self hd.ne']
    rw [if_neg (by omega)]
    positivity
  | succ n ih =>
    rw [sideReplay]
    by_cases e : r = y
    · subst r
      rw [sum_eq_zero]
      · simp [last,div_self hd.ne']
      intro z hz
      have h := permitted (g:=g) (r:=y) (a:=a) small hz
      omega
    rw [if_neg (by omega),zero_add]
    have cap : ((∑ z ∈ candidates g y r a,
        fee (endId z) (valueAt _root_.Uniform2754.SideEval.start fee g y scale (endId z) (r+g+1)) : ℕ) : ℚ) ≤
        (valueAt _root_.Uniform2754.SideEval.start fee g y scale r a : ℚ) :=
      Nat.cast_le.mpr (cumulative fee g y scale r a small (by omega))
    have bound := div_le_div_of_nonneg_right cap hd.le
    rw [Nat.cast_sum,sum_div] at bound
    refine le_trans (sum_le_sum fun z hz => ?_) bound
    have h := permitted (g:=g) (r:=r) (a:=a) small hz
    obtain ⟨mem,⟨⟨_,stop⟩,_⟩,_⟩ := mem_filter.mp hz
    change intervals.right z ≤ (y:ℤ) at stop
    have eq := (indexTile z mem (by omega)).2.2
    have tail := ih (endId z) (r+g+1) h.2.1
    rw [eq,show ((↑(r+g+1:ℕ)):ℤ)-1 = (r:ℤ)+g by omega] at tail
    refine le_trans (mul_le_mul_of_nonneg_left tail (nn z)) ?_
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (ok z mem stop _) hd.le

#print axioms generatedBound
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

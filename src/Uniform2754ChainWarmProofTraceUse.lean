import Uniform2754ChainWarmProofTraceRates
import Uniform2754ChainWarmProofTraceLink
import Uniform2754ChainWarmProofTraceTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
namespace Narrow.Carry
open WarmCore

def ceiling (d : Cube) (q n t j : ℕ) (i : Fin 16) (z : Bool) :=
  if z ∧ j=q then 0 else
    WarmCore.amount (d q n t) (2*i.val*(q+1)+2*j+(if z then 1 else 0))
def finalCeiling (d : Cube) (q n t j : ℕ) (i : Fin 16) :=
  WarmCore.amount (d q n t) (i.val*(q+1)+j)

theorem earlier {d : Cube} {w : ℕ} {P Q : Catalogue} {A B : Book}
    (ok : ∀ j,admissible (P j)) (oq : ∀ j,admissible (Q j))
    (pa : toBook P=A) (qb : toBook Q=B)
    (hw : radix w=255) (h : cubeOK (WarmCore.init A B) d)
    {k n t j : ℕ} (hq : k+n≤28) (ht : t≤n) (hj : j≤k+n)
    (z : Bool) (hz : z=true → j≠k+n) :
    splitPrice P Q (decide (t=0)) w (2^500) (k+n) (n-t) t j 0 z ≤
      ceiling d (k+n) n t j 0 z := by
  rw [ceiling,if_neg (fun e => hz e.1 e.2)]
  refine pairBound (k:=k) (by omega) hq ok oq ?_ hj z hz
  rw [pa,qb,hw]
  simpa only [WarmCore.init,Nat.add_sub_cancel] using WarmCore.price h hq (by omega : n≤k+n) ht

theorem middle {d : Cube} {w : ℕ} (hw : radix w=1445)
    (h : cubeOK (WarmCore.check book16_7_0 book16_7_2) d)
    {k n t j : ℕ} (hq : k+n≤28) (ht : t≤n) (hj : j≤k+n)
    (i : Fin 16) (z : Bool) (hz : z=true → j≠k+n) :
    splitPrice HistU16B7N0.catalogue HistU16B7N2.catalogue (decide (t=0)) w
      (2^500) (k+n) (n-t) t j i z ≤ ceiling d (k+n) n t j i z := by
  rw [ceiling,if_neg (fun e => hz e.1 e.2)]
  refine pairBound (k:=k) (by omega) hq good16_7_0 good16_7_2 ?_ hj z hz
  rw [link16_7_0,link16_7_2,hw]
  have e := WarmCore.price h hq (by omega : n≤k+n) ht
  simp only [WarmCore.check,Nat.add_sub_cancel,List.all_eq_true] at e
  exact e i (by simp)

theorem lastLayer {d : Cube} (h : cubeOK (WarmCore.last book16_8_1) d)
    {k n t j : ℕ} (hq : k+n≤28) (ht : t≤n) (hj : j≤k+n)
    (i : Fin 16) :
    finalCost HistU16B8N1.catalogue 8 (2^500) (k+n) (n-t) t j i ≤
      finalCeiling d (k+n) n t j i := by
  refine singleBound (k:=k) (v:=d (k+n) n t) (by omega) hq good16_8_1 ?_ hj
  rw [link16_8_1]
  have e := WarmCore.price h hq (by omega : n≤k+n) ht
  simp only [WarmCore.last,Nat.add_sub_cancel,List.all_eq_true] at e
  exact e i (by simp)

#print axioms earlier
#print axioms middle
#print axioms lastLayer

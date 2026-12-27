import Uniform2752LocalFourMenus
import Uniform2752LocalFourCost
import Uniform2754OrdinaryHistoryProbePickFundedBoard
import Uniform2754OrdinaryHistoryProbePickNetLedger

/-! Statement and proofs; built by the lead before landing.

LocalFour sections 2 and 3: the second row bound. `averaged_second` is the premise `second` of
`averaged_localFour`: the averaged row obeys `AveragedRowBound k n d (netComputed1 choose k n d)`,
for `3 ≤ n ≤ 28`. The proof follows `fromBoards` and `netChecks` with the packet statements of
`LocalFourMenus` in place of `Accepted`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalRanks Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool (futurePath through36)
variable {H : Type} [Fintype H] [DecidableEq H]

open Wide.History2754.Witness.Discount Ordinary2754.Second Full2754.Positive

open Pool (BatchData)
open Paired.History2754Arrival
open Pool.BatchData

theorem averaged_second (choose : Guide) (k : Fin 3) (n : ℕ) (d : Fin 4)
    (l : 3 ≤ n) (h : n ≤ 28) :
    AveragedRowBound k n d (netComputed1 choose k n d) := by
  intro c m S M g old r V A prior sv nv mv mid paid sectors b avail Z N sz nz mz nx bill last
  let a : BatchData (routeOf k) (routeOf k c) r b :=
    ⟨Event.width k,Prod.fst,S,V,Z,g,M,A,N,widthOK k,c.1.isLt,old,sv,nv,sz,nz,mv,mz,mid,nx⟩
  have hu := widthOK k
  have hw : ((routeOf k c).site 0).val < Event.width k := c.1.isLt
  have nn : 0 ≤ ∏ j,N j := prod_nonneg fun j _ =>
    (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (nx j))
  have unit : (∑ x ∈ Fintype.piFinset Z,averaged (routeOf k c) d m (routeOf k ∘ x)) ≤ ∏ j,N j := by
    refine le_trans (sum_le_sum fun _ _ =>
      avgOne (fun _ => avgOne (fun _ => suffixOne ..))) ?_
    rw [sum_const,nsmul_eq_mul,mul_one,Fintype.card_piFinset,Nat.cast_prod]
    exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j _ => Paired.totalHistory hu hw (nx j))
  by_cases cheap : netComputed1 choose k n d m g r b < 1
  · let q0 : Vector11 := fun i => ⟨0,by unfold radix;split <;> norm_num;split <;> norm_num⟩
    have cert : NumericMenus1 d m (Event.width k) g r b
        (netPlain1 (Event.width k) d g r b) (netShift1 (Event.width k) d g r b) := by
      refine ⟨?_,?_⟩
      · intro x t A B _
        exact (best1Iff _ _ _ _ _ _ _ _ _ _).mpr le_rfl
      · intro x t A B _
        exact (best1Iff _ _ _ _ _ _ _ _ _ _).mpr le_rfl
    have price : figure (r:=r) (b:=b) d n (Ordinary2754.cap n) m (choose k n d m g r b)
        (netPlain1 (Event.width k) d g r b) (netShift1 (Event.width k) d g r b) ≤
        netComputed1 choose k n d m g r b := le_max_right ..
    have size : Fintype.card (Fin n) ≤ 78 := by simp;omega
    obtain ⟨near,far,bounds,limit⟩ := a.normalizedBoards1 d q0 n (Ordinary2754.cap n) m
      (choose k n d m g r b) size (a.funding paid bill) cert price
    have fin := a.certified1 d q0 n (Ordinary2754.cap n) m (choose k n d m g r b) bounds
      prior (by simp) (Ordinary2754.forecast n l h).limits (Fintype.piFinset Z) (Subset.refl _)
    rw [meanSum] at fin
    exact fin.trans limit
  exact unit.trans (le_mul_of_one_le_right nn (le_of_not_gt cheap))

#print axioms averaged_second
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

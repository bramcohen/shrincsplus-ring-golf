import Uniform2754OrdinaryHistoryProbePickBill
import Uniform2754OrdinaryHistoryOmitWhole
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

def BoardChecks (k : Fin 3) (n : ℕ) (d : Fin 4) (C : RowCost (Fin n)) : Prop :=
  ∀ (c : Core k) (m : Paired.Mask) (r : Fin n → Choice) (b : Fin n → Run)
    (a : BatchData (routeOf k) (routeOf k c) r b), a.u = Event.width k →
    (∀ j,Wide.History2754.Witness.before (r j) d) →
    b ∈ Wide.available a.u 8 (afterwards 7 a.g defer r) →
    (∀ j,a.A j = a.M j * Paired.cost (a.g j) a.u 7 (defer r j) (r j)) →
    (∀ j,a.N j = a.A j * Wide.fee a.u 8 (afterwards 7 a.g defer r j) (b j)) →
    (∀ j,a.V j = Paired.sector (routeOf k) (routeOf k c) 7 (a.S j) (r j)) →
    (∀ j,a.Z j = Paired.sector (routeOf k) (routeOf k c) 8 (a.V j) (.plain (b j))) →
    C m a.g r b < 1 →
    ∃ (s : Selection) (q0 : Vector11) (near far : BatchData.Board (Fin n)),
      a.PricedMenus d q0 m near far ∧
      BatchData.figure (r:=r) (b:=b) d n (Ordinary2754.cap n) m s near far ≤
        (∏ j,a.N j) * C m a.g r b

theorem fromBoards (k : Fin 3) (n : ℕ) (d : Fin 4) (C : RowCost (Fin n))
    (l : 3 ≤ n) (h : n ≤ 28) (prices : BoardChecks k n d C) :
    AveragedRowBound k n d (limitedRow C) := by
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
  unfold limitedRow
  rw [mul_min_of_nonneg _ _ nn,mul_one]
  refine le_min ?_ unit
  by_cases cheap : C m g r b < 1
  · obtain ⟨s,q0,near,far,bounds,limit⟩ :=
      prices c m r b a rfl prior avail paid bill sectors last cheap
    have cert := a.certified d q0 n (Ordinary2754.cap n) m s (by simp;omega) bounds
      prior (by simp) (Ordinary2754.forecast n l h).limits (Fintype.piFinset Z) (Subset.refl _)
    rw [meanSum] at cert
    exact cert.trans limit
  exact unit.trans (le_mul_of_one_le_right nn (le_of_not_gt cheap))

#print axioms fromBoards
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

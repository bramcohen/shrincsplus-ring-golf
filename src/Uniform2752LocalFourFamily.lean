import Uniform2752LocalFourReprice
import Uniform2752LocalFourFee
import Uniform2754OrdinaryHistoryProbePickMarketRow
import Uniform2754OrdinaryHistoryProbePickUnitFee
import Uniform2754ChainRimRoles
import Uniform2754ChainRimUnit
import Uniform2754ChainRimOwners
import Uniform2754ChainRimWarmCore

/-! Statement and proofs; built by the lead before landing.

LocalFour section 2: the family a'. `batchRow1` is `batchRow` except at an idle label, where the
row is `idleRepriced` (status pending, cost `Warm.basicWeight v N`, mass `N`). `realized1` says the
packet is still bounded by the direct sum of the new family, since the direct sum depends only on
choices, pool and pay. `massRatio1` and `tailRatio1` are the two scaling equalities against `fee1`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
open Assignment PhysicalSum
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X]
    {r : H → Choice} {b : H → Run} {w : Path} {p : X → Path}

theorem palette_idle {D : Type} [Fintype D] [DecidableEq D] (early late : Chart)
    (y : Named D early.D late.D r b) (j : H) (h : BatchData.idleLabel early late r b y j) :
    palette r b early late y j = {((none : Option Wide.Ticket),(none : Option Wide.Ticket))} := by
  obtain ⟨ok,off,l⟩ := h
  obtain ⟨he,hl⟩ := ChainRim.pairNE ok
  have ff := ChainRim.offBoth (y:=y) off
  rw [ChainRim.rectangle,ChainRim.visitsNone _ _ j he ff.2,ChainRim.visitsNone _ _ j hl l,
    singleton_product_singleton]

namespace BatchData
variable (a : BatchData p w r b) (d : Fin 4) (q0 : Vector11)
  {D : Type} [Fintype D] [DecidableEq D] (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
  (early late : Chart)
  (y : Named D early.D late.D r b) (order : Equiv.Perm (Fin (Fintype.card a.Away)))

theorem batchRow_choices (k : Fin (Fintype.card a.Away)) :
    (a.batchRow d q0 root score early late y order k).choices =
      palette r b early late y (a.labels (order k)) := rfl

theorem batchRow_pool_le (k : Fin (Fintype.card a.Away)) (i : PairBid) :
    (a.batchRow d q0 root score early late y order k).pool i ⊆ a.Z (a.labels (order k)) :=
  (filter_subset _ _).trans (poolSmaller (p:=p) (w:=w) (d:=d) (Z:=a.Z) (root (Assignment.front r b y).1)
    (firstOwners r b y) (score (Assignment.front r b y).1) (a.labels (order k)))

theorem noncenter' (k : Fin (Fintype.card a.Away)) :
    (Wide.plainAfter (afterwards 7 a.g defer r) 8 b (fun _ => true) (a.labels k)).live=false :=
  a.noncenter k

def batchRow1 (k : Fin (Fintype.card a.Away)) : BidRow PairBid p w q0 :=
  if idleLabel early late r b y (a.labels (order k)) then
    PhysicalSum.idleRepriced a.hu a.hw (a.next (a.labels (order k))) (a.noncenter' (order k))
      (a.batchRow d q0 root score early late y order k)
      (a.batchRow_pool_le d q0 root score early late y order k)
  else a.batchRow d q0 root score early late y order k

theorem realized1 :
    packet r b early late (restored d a.Z a.indexing a.centers q0 root score) y ≤
      PhysicalSum.direct uniformRank a.centers (fun k => a.batchRow1 d q0 root score early late y order k) := by
  refine (a.realized d q0 root score early late y order).trans (le_of_eq ?_)
  symm
  apply PhysicalSum.direct_congr
  · intro k
    show (a.batchRow1 d q0 root score early late y order k).choices = _
    unfold batchRow1; split_ifs <;> rfl
  · intro k
    show (a.batchRow1 d q0 root score early late y order k).pool = _
    unfold batchRow1; split_ifs <;> rfl
  · intro k
    show (a.batchRow1 d q0 root score early late y order k).pay = _
    unfold batchRow1; split_ifs <;> rfl

theorem massRatio1 (paid : a.Funded) (k : Fin (Fintype.card a.Away)) :
    (a.batchRow1 d q0 root score early late y order k).M =
      a.N (a.labels (order k)) *
        fee1 d root score early late a.u a.g r b y (a.labels (order k)) false := by
  by_cases h : idleLabel early late r b y (a.labels (order k))
  · have e : a.batchRow1 d q0 root score early late y order k =
        PhysicalSum.idleRepriced a.hu a.hw (a.next (a.labels (order k))) (a.noncenter' (order k))
          (a.batchRow d q0 root score early late y order k)
          (a.batchRow_pool_le d q0 root score early late y order k) := if_pos h
    rw [e,PhysicalSum.idleRepriced_M,fee1_idle d root score early late a.u a.g r b y _ _ h,
      a.batchRow_choices,palette_idle early late y _ h]
    simp [batchRow,BidRow.localRow,BidRow.owner,BidRow.ofBox,Reentry.Partial.Warm.basicWeight]
  · have e : a.batchRow1 d q0 root score early late y order k =
        a.batchRow d q0 root score early late y order k := if_neg h
    rw [e,fee1_busy d root score early late a.u a.g r b y _ _ h]
    exact a.massRatio d q0 root score early late y order paid k

theorem tailRatio1 (paid : a.Funded) (k : Fin (Fintype.card a.Away)) :
    (a.batchRow1 d q0 root score early late y order k).b =
      a.N (a.labels (order k)) *
        fee1 d root score early late a.u a.g r b y (a.labels (order k)) true := by
  by_cases h : idleLabel early late r b y (a.labels (order k))
  · have e : a.batchRow1 d q0 root score early late y order k =
        PhysicalSum.idleRepriced a.hu a.hw (a.next (a.labels (order k))) (a.noncenter' (order k))
          (a.batchRow d q0 root score early late y order k)
          (a.batchRow_pool_le d q0 root score early late y order k) := if_pos h
    rw [e,PhysicalSum.idleRepriced_b,fee1_idle d root score early late a.u a.g r b y _ _ h,
      a.batchRow_choices,palette_idle early late y _ h]
    have n := congrFun (Reentry.Partial.Warm.normalScale
      (Wide.plainAfter (afterwards 7 a.g defer r) 8 b (fun _ => true) (a.labels (order k)))
      (a.N (a.labels (order k)))) true
    simp only [PhysicalSum.ChainRim.status,batchRow,BidRow.localRow,BidRow.owner,BidRow.ofBox,
      sum_singleton,one_mul]
    exact n
  · have e : a.batchRow1 d q0 root score early late y order k =
        a.batchRow d q0 root score early late y order k := if_neg h
    rw [e,fee1_busy d root score early late a.u a.g r b y _ _ h]
    exact a.tailRatio d q0 root score early late y order paid k

#print axioms realized1
#print axioms massRatio1
#print axioms tailRatio1
end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

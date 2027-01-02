import Uniform2752LocalFourReprice
import Uniform2752LocalFourFee
import Uniform2754OrdinaryHistoryProbePickMarketRow
import Uniform2754OrdinaryHistoryProbePickUnitFee
import Uniform2754ChainRimRoles
import Uniform2754ChainRimUnit
import Uniform2754ChainRimOwners
import Uniform2754ChainRimWarmCore
import Uniform2754OrdinaryHistoryProbePickUnitInvoice
import Uniform2754OrdinaryHistoryProbePickAccepted
import Uniform2754OrdinaryHistoryProbePickCertified
import Uniform2754OrdinaryHistoryProbePickNetBoard
import Uniform2752LocalFourCost
import Uniform2754OrdinaryHistoryProbePickFundedBoard
import Uniform2754OrdinaryHistoryProbePickNetLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
noncomputable section
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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

end BatchData
end Seam.Pool
end
noncomputable section
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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
namespace BatchData
variable (a : BatchData p w r b) (d : Fin 4) (q0 : Vector11)
  {D : Type} [Fintype D] [DecidableEq D] (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
  (early late : Chart)
  (y : Named D early.D late.D r b) (order : Equiv.Perm (Fin (Fintype.card a.Away)))

open Signed

def netInvoice1 :=
  mix (netList true (fun i => fee1 d root score early late a.u a.g r b y (a.labels (order i))))
    (rateTable (Fintype.card a.Live)) 0

theorem cancelAll1 (funded : a.Funded) :
    (∏ i,(a.centers i).M) *
      mix (wholeList (a.batchRow1 d q0 root score early late y order))
        (rateTable (Fintype.card a.Live)) 0 =
      (∏ j,a.N j) * a.netInvoice1 d root score early late y order := by
  have step := netCost (a.batchRow1 d q0 root score early late y order)
    (fun i => a.N (a.labels (order i)))
    (fun i => fee1 d root score early late a.u a.g r b y (a.labels (order i)))
    (fun i => (a.endPositive _).le) (a.massRatio1 d q0 root score early late y order funded)
    (a.tailRatio1 d q0 root score early late y order funded) (rateTable (Fintype.card a.Live)) 0 true
  simp only [↓reduceIte] at step
  have prod : (∏ i,a.N (a.labels (order i))) = a.base :=
    Equiv.prod_comp order (fun i => a.N (a.labels i))
  rw [step,prod,←mul_assoc,a.invoiceFactor]
  rfl

theorem earned1 (size : Fintype.card H ≤ 78) (funded : a.Funded)
    (sort : Named D early.D late.D r b → Equiv.Perm (Fin (Fintype.card a.Away)))
    {v : ℚ} (bound : ∑ x,a.netInvoice1 d root score early late x (sort x) ≤ v) :
    (∑ x : Named D early.D late.D r b,packet r b early late
      (restored d a.Z a.indexing a.centers q0 root score) x) ≤ (∏ j,a.N j) * v := by
  have cnt : Fintype.card a.Live + Fintype.card a.Away ≤ 78 := by
    rw [←Fintype.card_congr a.indexing,Fintype.card_sum,Fintype.card_fin] at size
    exact size
  refine le_trans (sum_le_sum fun y _ => (a.realized1 d q0 root score early late y (sort y)).trans
    (everyFlat uniformRank (rankTotal q0) (fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
      (fun _ _ => rfl) (fun _ _ => rfl) a.centers _ cnt)) ?_
  simp_rw [a.cancelAll1 d q0 root score early late _ _ funded]
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left bound (prod_nonneg fun j _ => (a.endPositive j).le)

theorem numericEarned1 (size : Fintype.card H ≤ 78) (funded : a.Funded) {v : ℚ}
    (bd : numericBound1 d root score early late a.u a.g r b v) :
    (∑ x : Named D early.D late.D r b,packet r b early late
      (restored d a.Z a.indexing a.centers q0 root score) x) ≤ (∏ j,a.N j) * v := by
  obtain ⟨sort,limit⟩ := bd
  exact a.earned1 d q0 root score early late size funded sort limit

end BatchData
end Seam.Pool
end
noncomputable section
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}

open Assignment PhysicalSum
namespace BatchData
variable (a : BatchData p w r b) (d : Fin 4) (q0 : Vector11)

open Wide.History2754.Witness.Discount (Selection)
open Wide.History2754.Draws
variable (Q z : ℕ) (m : Paired.Mask) (s : Selection)

def PacketPaid {D : Type} [Fintype D] [DecidableEq D] (root : (D ↪ H) → Option H)
    (score : (D ↪ H) → H → ℕ) (early late : Chart) (value : ℚ) : Prop :=
  (∑ x : Named D early.D late.D r b,packet r b early late
    (restored d a.Z a.indexing a.centers q0 root score) x) ≤ value

structure PacketMenus (near far : Board H) : Prop where
  plain : ∀ x (t : Scored H) A B,EligibleCharts (b:=b) d m x A B →
    a.PacketPaid (D:=t.D) d q0 (fun _ => none)
      (fun v => t.apply v (fun _ => 0)) A B (near x t A B)
  shifted : ∀ x (t : Scored H) A B,EligibleCharts (b:=b) d m x A B →
    a.PacketPaid (D:=Unit ⊕ t.D) d q0 (fun v => some ((separate v).1 ()))
      (fun v => t.apply (separate v).2 (fun _ => 0)) A B (far x t A B)

theorem amountBound1 {near far : Board H} (cert : a.PacketMenus d q0 m near far) :
    PhysicalSum.amount (r:=r) (b:=b) d a.Z a.indexing a.centers q0 Q z m s ≤
      figure (r:=r) (b:=b) d Q z m s near far := by
  apply Reentry.avgMono
  intro x
  unfold contest
  dsimp only
  apply add_le_add
  · apply scoreMono
    intro t
    exact menusBound Q z r b m d x s.early s.fuel7 s.late s.fuel8 [0,1,2,3] (by decide)
      _ (near x t) (fun A B hA hB => cert.plain x t A B ⟨hA,hB⟩)
  apply scoreMono
  intro t
  exact menusBound Q z r b m d x s.early s.fuel7 s.late s.fuel8 [0,1,2,3] (by decide)
    _ (far x t) (fun A B hA hB => cert.shifted x t A B ⟨hA,hB⟩)

theorem certified1 {near far : Board H} (cert : a.PacketMenus d q0 m near far)
    (prior : ∀ i,Wide.History2754.Witness.before (r i) d) (hq : Fintype.card H ≤ Q) (valid : Wave.valid Q z)
    (R : Finset (H → X)) (sub : R ⊆ Fintype.piFinset a.Z) :
    mean2 (fun y t => ∑ x ∈ R,Wide.History2754.Witness.verifiedSuffix d
      (futurePath w y t false false) m (p ∘ x)) ≤
        figure (r:=r) (b:=b) d Q z m s near far := by
  refine le_trans ?_ (a.amountBound1 d q0 Q z m s cert)
  exact PhysicalSum.physical (r:=r) d a.Z a.indexing a.centers q0 a.noDark
    (fun _ => rfl) Q z m s R sub prior hq valid
    (fun x hx j => a.mv j _ (a.sz j (Fintype.mem_piFinset.mp (sub hx) j)))
    (fun x hx j => a.mz j _ (Fintype.mem_piFinset.mp (sub hx) j))

structure NumericMenus1 (u : ℕ) (g : H → Status) (r : H → Choice) (b : H → Run)
    (near far : Board H) : Prop where
  plain : ∀ x (t : Scored H) A B,EligibleCharts (b:=b) d m x A B →
    numericBound1 (D:=t.D) d (fun _ => none)
      (fun v => t.apply v (fun _ => 0)) A B u g r b (near x t A B)
  shifted : ∀ x (t : Scored H) A B,EligibleCharts (b:=b) d m x A B →
    numericBound1 (D:=Unit ⊕ t.D) d (fun v => some ((separate v).1 ()))
      (fun v => t.apply (separate v).2 (fun _ => 0)) A B u g r b (far x t A B)

theorem normalizedBoards1 (size : Fintype.card H ≤ 78) (funded : a.Funded) {near far : Board H}
    (cert : NumericMenus1 d m a.u a.g r b near far) {price : ℚ}
    (total : figure (r:=r) (b:=b) d Q z m s near far ≤ price) :
    ∃ l h : Board H,a.PacketMenus d q0 m l h ∧
      figure (r:=r) (b:=b) d Q z m s l h ≤ (∏ j,a.N j)*price := by
  let c := ∏ j,a.N j
  have pos : 0 ≤ c := prod_nonneg fun j _ => (a.endPositive j).le
  refine ⟨scaleBoard c near,scaleBoard c far,⟨?_,?_⟩,?_⟩
  · intro x t A B h
    exact a.numericEarned1 d q0 _ _ A B size funded (cert.plain x t A B h)
  · intro x t A B h
    exact a.numericEarned1 d q0 _ _ A B size funded (cert.shifted x t A B h)
  rw [figureScale _ _ _ _ _ _ _ pos]
  exact mul_le_mul_of_nonneg_left total pos

end BatchData
end Seam.Pool
end
noncomputable section
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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

end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

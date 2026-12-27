import Uniform2752LocalFourFamily
import Uniform2754OrdinaryHistoryProbePickUnitInvoice
import Uniform2754OrdinaryHistoryProbePickAccepted

/-! Statement and proofs; built by the lead before landing.

LocalFour section 3: the packet sum is paid by the second invoice. `netInvoice1` is `netInvoice`
with `fee1` in place of `unitFee`; `cancelAll1` is `cancelAll` for the family `batchRow1`;
`earned1` bounds the sum of the packets over all named assignments by the product of the final
masses times a bound for the second invoices, and `numericEarned1` states it for `numericBound1`. -/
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

#print axioms cancelAll1
#print axioms earned1
#print axioms numericEarned1
end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

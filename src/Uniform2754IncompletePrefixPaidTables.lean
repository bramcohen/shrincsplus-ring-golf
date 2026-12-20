import Uniform2754IncompletePrefixForestTable
import Uniform2754IncompletePrefixAreaTable
import Uniform2754IncompletePrefixPaidInvoices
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

namespace Stem

structure PriceTable (A : Row t) (q L : ℕ) (S : Finset Layout.Outline) : Prop where
  explicit : A.explicitForest L = true → ∀ c, 2 ≤ c → c ≤ q → ForestTable A q L c S
  area : A.explicitForest L = false → AreaTable A q L (Secondary.height t L) S

theorem PriceTable.invoices {S : Finset Layout.Outline} {A : Row (j.val+1)}
    (tab : PriceTable A q L S) (ok : Layout.Covers j k L q S) :
    InvoiceChecks (j:=j) A k q L where
  explicit e c lo hi := (tab.explicit e c lo hi).invoice ok
  area e := (tab.area e).invoice ok

theorem paidOfTables {D : GapData}
    (data : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      SuffixChecks (D j k i) (i.val+1))
    (stored : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      Layout.Stored j k (Nat.succ_pos i.val) (D j k i).moment)
    (fees : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      ∀ s ∈ range (gapLimit (i.val+1) (j.val+1+11)),
        ∃ S, Layout.Covers j k (s+1) (i.val+1) S ∧ PriceTable (D j k i) (i.val+1) (s+1) S) :
    Paid D := by
  apply paidOfInvoices data stored
  intro j hj k i lo s hs
  obtain ⟨_,ok,tab⟩ := fees j hj k i lo s hs
  exact tab.invoices ok

#print axioms paidOfTables
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

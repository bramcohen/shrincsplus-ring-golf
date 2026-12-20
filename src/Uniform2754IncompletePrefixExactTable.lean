import Uniform2754IncompletePrefixExactArea
import Uniform2754IncompletePrefixSideTable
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

structure ExactTable (A : Row t) (m q L : ℕ) : Prop where
  explicit : A.explicitForest L = true → ∀ c, 2 ≤ c → c ≤ q → SideForest A q L c m
  area : A.explicitForest L = false → ExactArea A m q L (Secondary.height t L)

theorem ExactTable.invoices {A : Row (j.val+1)} {m : ℕ} (tab : ExactTable A m q L)
    (small : m ≤ Layout.minAge k (j.val+1)) :
    InvoiceChecks (j:=j) A k q L where
  explicit e c lo hi := by
    obtain ⟨choice,markers⟩ := tab.explicit e c lo hi
    have forest : ForestTable A q L c (Layout.pairedCoverSet m q L) :=
      ⟨fun nonempty => (choice nonempty).invoice,markers⟩
    exact forest.invoice (Layout.pairedCover j k _ _ small)
  area e := (tab.area e).invoice small

theorem paidOfExact {D : GapData}
    (data : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      SuffixChecks (D j k i) (i.val+1))
    (stored : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      Layout.Stored j k (Nat.succ_pos i.val) (D j k i).moment)
    (fees : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      ∀ s ∈ range (gapLimit (i.val+1) (j.val+1+11)),
        ∃ m ≤ Layout.minAge k (j.val+1), ExactTable (D j k i) m (i.val+1) (s+1)) : Paid D := by
  apply paidOfInvoices data stored
  intro j hj k i lo s hs
  obtain ⟨m,hm,tab⟩ := fees j hj k i lo s hs
  exact tab.invoices hm

#print axioms paidOfExact
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

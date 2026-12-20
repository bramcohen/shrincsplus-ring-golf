import Uniform2754IncompletePrefixAreaInvoice
import Uniform2754IncompletePrefixForestInvoice
import Uniform2754IncompletePrefixCharges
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

structure InvoiceChecks (A : Row (j.val+1)) (k : Fin 3) (q L : ℕ) : Prop where
  explicit : A.explicitForest L = true → ∀ c, 2 ≤ c → c ≤ q →
    ForestInvoice (j:=j) A k q L c
  area : A.explicitForest L = false → AreaInvoice (j:=j) A k q L (Secondary.height (j.val+1) L)

theorem InvoiceChecks.charges {A : Row (j.val+1)} (h : InvoiceChecks (j:=j) A k q L)
    (hn : 0 < q) (early : j.val < 34) (stored : Layout.Stored j k hn A.moment) :
    Charges (j:=j) A k q L where
  explicit e c lo hi := (h.explicit e c lo hi).checks hn early stored
  area e := (h.area e).checks hn early stored

theorem paidOfInvoices {D : GapData}
    (data : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      SuffixChecks (D j k i) (i.val+1))
    (stored : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      Layout.Stored j k (Nat.succ_pos i.val) (D j k i).moment)
    (fees : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      ∀ s ∈ range (gapLimit (i.val+1) (j.val+1+11)),
        InvoiceChecks (j:=j) (D j k i) k (i.val+1) (s+1)) : Paid D := by
  apply paidOfCharges data
  intro j hj k i lo s hs
  exact (fees j hj k i lo s hs).charges (Nat.succ_pos _) (by unfold inRange at hj; omega)
    (stored j hj k i lo)

#print axioms paidOfInvoices
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

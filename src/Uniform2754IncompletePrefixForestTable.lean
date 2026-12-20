import Uniform2754IncompletePrefixOutlineInvoice
import Uniform2754IncompletePrefixForestInvoice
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
namespace Stem
variable {c : ℕ} {A : Row (j.val+1)} {S : Finset Layout.Outline}

def ForestTable (A : Row t) (q L c : ℕ) (S : Finset Layout.Outline) :=
  ((∃ b, (Forest.group q t L c b).Nonempty) →
    Nonempty (Layout.OutlineInvoice S q L (Secondary.height t L) c (A.primary L c))) ∧
  ∃ level : Fin (A.forest L c).length → ℕ,
    (∀ b, 1 ≤ b → b ≤ Secondary.height t L →
      (Forest.group q t L c b).Nonempty → ∃ i, level i = b) ∧
    ∀ i, let v := (A.forest L c).get i;
      ∀ r ≤ q, Required v r →
        (0 < r → labelPrice A.roots r 0 = 0) ∧
        markerBill A.roots q t L c (level i) r ≤ (v.marks r : ℚ)

theorem ForestTable.invoice (tab : ForestTable A q L c S) (ok : Layout.Covers j k L q S) :
    ForestInvoice (j:=j) A k q L c := by
  obtain ⟨primaryCost,level,all,terms⟩ := tab
  refine ⟨level,all,fun i => ⟨?_,terms i⟩⟩
  intro s hs
  obtain ⟨inv⟩ := primaryCost ⟨level i,s,hs⟩
  exact inv.invoices ok (mem_powerset.mp (mem_filter.mp hs).1) (mem_filter.mp hs).2.1

#print axioms ForestTable.invoice
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

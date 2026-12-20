import Uniform2754IncompletePrefixMixedColumns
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
variable {c : ℕ} {A : Row (j.val+1)}

def ForestInvoice (A : Row (j.val+1)) (k : Fin 3) (q L c : ℕ) :=
  ∃ level : Fin (A.forest L c).length → ℕ,
    (∀ b, 1 ≤ b → b ≤ Secondary.height (j.val+1) L →
      (Forest.group q (j.val+1) L c b).Nonempty → ∃ i, level i = b) ∧
    ∀ i, let v := (A.forest L c).get i;
      (∀ s ∈ Forest.group q (j.val+1) L c (level i),
        Layout.Invoices j k L q s (A.primary L c)) ∧
      ∀ r ≤ q, Required v r →
        (0 < r → labelPrice A.roots r 0 = 0) ∧
        markerBill A.roots q (j.val+1) L c (level i) r ≤ (v.marks r : ℚ)

theorem ForestInvoice.checks (hn : 0 < q) (early : j.val < 34)
    (stored : Layout.Stored j k hn A.moment) (inv : ForestInvoice (j:=j) A k q L c) :
    ExplicitChecks (j:=j) A k q L c := by
  obtain ⟨level,all,terms⟩ := inv
  refine ⟨level,all,fun i => ⟨?_,(terms i).2⟩⟩
  intro s hs
  have card : s.card = c := (mem_filter.mp hs).2.1
  have lim := Layout.mixedColumns hn early _ stored s _ ((terms i).1 s hs)
  rw [card] at lim
  exact lim

#print axioms ForestInvoice.checks
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

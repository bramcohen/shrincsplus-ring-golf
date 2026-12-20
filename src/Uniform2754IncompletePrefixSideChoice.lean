import Uniform2754IncompletePrefixFlagTotal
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
namespace Stem.Layout
variable {h c : ℕ} {P : _root_.Uniform2754.IncompleteRows.Primary}

theorem OutlineInvoice.restrictTo {S T : Finset Outline}
    (inv : OutlineInvoice S q L h c P) (sub : T ⊆ S) :
    Nonempty (OutlineInvoice T q L h c P) := by
  refine ⟨⟨inv.a,inv.w,fun o ho => inv.nn o (sub ho),fun o ho => inv.pos o (sub ho),
    ?_,?_,fun o ho => inv.prices o (sub ho)⟩⟩
  · exact (sum_le_sum_of_subset_of_nonneg sub (fun o ho _ => inv.nn o ho)).trans inv.scalar
  intro e he
  exact (sum_le_sum_of_subset_of_nonneg sub (fun o ho _ => inv.pos o ho e he)).trans
    (inv.degree e he)

def SideChoice (m q L h c : ℕ) (P : _root_.Uniform2754.IncompleteRows.Primary) :=
  ∃ b : ℕ → Spot → ℚ, (∀ i z, 0 ≤ b i z) ∧
    (unitTotal m q L P.p (scalarBonus L h c b P.p) ≤ (P.scalar : ℚ) ∨
      (flagTotal m q L h c b P.p ≤ (P.scalar : ℚ) ∧
        ∃ d : ℕ → Spot → ℚ, (∀ i z, 0 ≤ d i z) ∧
          ∀ e ∈ range (q+1-c), degreeTotal m q L h c e d ≤ (P.degree e : ℚ)))

theorem SideChoice.invoice {m : ℕ} (choice : SideChoice m q L h c P) :
    Nonempty (OutlineInvoice (pairedCoverSet m q L) q L h c P) := by
  obtain ⟨b,nn,branch⟩ := choice
  rcases branch with scalar|⟨cap,d,nd,degree⟩
  · obtain ⟨inv⟩ := scalarInvoice m q L h c nn P scalar
    exact inv.restrictTo (pairedSub m q L)
  exact pairedInvoice m q L h c nn nd P cap degree

#print axioms SideChoice.invoice
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

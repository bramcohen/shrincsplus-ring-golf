import Uniform2754IncompletePrefixScalarPrice
import Uniform2754IncompletePrefixDegreePrice
import Uniform2754IncompletePrefixScalarColumns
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

def Invoices (j : Fin 44) (k : Fin 3) (L q : ℕ) (s : Finset Spot)
    (P : _root_.Uniform2754.IncompleteRows.Primary) :=
  ∃ (a : Outline → ℚ) (w : Outline → ℕ → ℚ),
    (∑ o ∈ outlines j k L q, a o ≤ (P.scalar : ℚ)) ∧
    (∀ e ∈ range (q+1-s.card), ∑ o ∈ outlines j k L q, w o e ≤ (P.degree e : ℚ)) ∧
    ∀ d : ↥(catalog j k L q), let o := outline (plan d);
      (0 ≤ a o ∧ DegreePrice d s (w o)) ∨
      ((∀ e ∈ range (q+1-s.card), 0 ≤ w o e) ∧ ScalarPrice d s P.p (a o))

theorem mixedColumns (hn : 0 < q) (early : j.val < 34)
    (M : ℕ → ℚ≥0) (stored : Stored j k hn M) (s : Finset Spot)
    (P : _root_.Uniform2754.IncompleteRows.Primary) (inv : Invoices j k L q s P) :
    totalColumn (fun x : Index j k L q => primary x) (fun _ => 1) prices s ≤
      2 * (P.mass M q s.card : ℚ) := by
  obtain ⟨a,w,scalar,degree,top⟩ := inv
  have lim := mul_le_mul_of_nonneg_left (mix _ a w M P q s.card scalar degree)
    (show (0:ℚ) ≤ 2 by norm_num)
  rw [mul_sum] at lim
  refine (groupColumns j k L q s).trans (le_trans ?_ lim)
  refine outlineTotal hn early _ (fun d => flatColumnNN d s) _ ?_
  intro d
  rw [factor,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rcases top d with h|h
  · exact degreePrice _ M P.p stored.bound d s h.1 h.2
  exact scalarPrice _ M P.p P.positive stored.bound d s h.1 h.2

#print axioms mixedColumns
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

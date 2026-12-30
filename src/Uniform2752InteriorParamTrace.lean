import Uniform2752InteriorParamSlice
import Uniform2752InteriorBandArrivalLaw

/-! The mandatory date is a factor outside the string of extras. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival
open Finset
set_option autoImplicit false
noncomputable section
variable {D : Type} [Fintype D] {m : ℕ}

/-- The compulsory factor is already priced. Only the m extra arrivals
use the rank product and factorial, even at m = 0. -/
theorem mandatoryRow (p : D → ℚ) (P c factor : ℚ)
    (cap : ∀ d, p d ≤ P) (pos : 0 ≤ factor)
    (order : (Fin m → D) → Equiv.Perm (Fin m))
    (w : (Fin m → D) → ℚ) (nn : ∀ xs, 0 ≤ w xs) :
    (∑ xs, factor * w xs * ∏ i, net (p (xs (order xs i))) c i.val) / divisor 2048 m ≤
      factor * (((∑ xs, w xs) / divisor 2048 m) * ∏ i : Fin m, net P c i.val) := by
  simp_rw [mul_assoc factor]
  rw [← mul_sum, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (compulsory p P c cap (by norm_num) order w nn) pos

theorem ordinaryRow (p : D → ℚ) (P c : ℚ) (cap : ∀ d, p d ≤ P)
    (order : (Fin (m+1) → D) → Equiv.Perm (Fin (m+1)))
    (w : (Fin (m+1) → D) → ℚ) (nn : ∀ xs, 0 ≤ w xs) :
    (∑ xs, w xs * bill p c xs (order xs)) / divisor 2048 (m+1) ≤
      ∑ d, forced 2048 w d * net (p d) c 0 / (2*2048*(m+1)) * tail (n := m) P c :=
  law_bound p P c cap (by norm_num) order w nn

theorem emptyRow (w : (Fin 0 → D) → ℚ) :
    (∑ xs, w xs) / divisor 2048 0 = w Fin.elim0 := by
  rw [sum_eq_single_of_mem Fin.elim0 (mem_univ _)
    (fun x _ ne => (ne (funext fun i => Fin.elim0 i)).elim)]
  simp [divisor]

#print axioms mandatoryRow
#print axioms ordinaryRow
#print axioms emptyRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch RootElim InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
variable {k : Fin 3} {q : ℕ}

variable {F : Family k q} {c : Case} {n : ℕ}
    {G : ℕ → ℕ → ℚ} {w : ℕ → State → State → ℚ}

/-- Quantify over a supported trace once, with no case split on State. -/
def RowsAt (F : Family k q) (c : Case) (g : Program State) :=
  ∀ u : Program.Trace State 11, supported F c u →
    ∃ (B : Fin 11 → Type) (_ : ∀ i, Fintype (B i)) (X : Type),
      Nonempty (TokenRows F c g u B X)

theorem allTraces (pos : ∀ a b, 0 ≤ G a b) (nn : ∀ b s x, b < 11 → 0 ≤ w b s x)
    (rows : RowsAt F c (program n q G w)) :
    FullPayment F c (program n q G w) := by
  refine full_of_slices pos ?_
  intro u
  by_cases live : supported F c u
  · obtain ⟨B,fin,X,⟨r⟩⟩ := rows u live
    exact ⟨B,fin,X,⟨r.toSlices⟩⟩
  · exact ⟨fun _ => Unit,inferInstance,Empty,inactive live _ nn⟩

theorem stepE (pos : ∀ a b, 0 ≤ G a b) (nn : ∀ b s x, b < 11 → 0 ≤ w b s x)
    (rows : RowsAt F c (program n q G w)) (u : Program.Trace State 11) :
    (∑ x ∈ F.toPaths.members selected c with trace c x = u, fee F x) ≤
      (program n q G w).charge u :=
  marked_payment F c _ rfl (allTraces pos nn rows) u

#print axioms state_size
#print axioms allTraces
#print axioms stepE
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History

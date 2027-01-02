import ReaderMeasureRows2752
import ReaderMeasureGrid2752
import Uniform2752ReaderGridTop

/-! Actual gridMean and gate equations on the uniform reference rows.
See ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf Alias29.Shortage Finset
open Alias29.U2752.Coupled (dest fillFree)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.ReaderService (Desk)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (gridMean)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 550

theorem Space.mean (s : Space) (n : ℕ) (g : s.Leaf n → ℚ) :
    gridMean (fun (ω : s.Rows n) a b => g (s.cell n ω (a,b))) =
      ∑ b, s.wt n b * g b := by
  have cost : (Fintype.card (s.Rows n) : ℚ) * (2^128 * 2^128) = denominator (s.draw n) := by
    have h := s.rows_card n
    rw [Fintype.card_prod,Fintype.card_fin] at h
    exact_mod_cast h
  have hp : (denominator (s.draw n) : ℚ) ≠ 0 := by
    exact_mod_cast (denominator_pos (s.draw n)).ne'
  have sums := s.row_sum n g
  simp only [Fintype.sum_prod_type] at sums
  rw [gridMean,cost,sums]
  exact mul_div_cancel_left₀ _ hp

namespace Common
variable {d : Draw} {V : Type} (m : Common d V) (n : ℕ)

abbrev Rows := m.book.space.Rows n
def delta (ω : m.Rows n) :=
  (m.data ω.1.1).layer (m.plan ω.1.1) (m.options ω.1.1) (m.opening ω.1.1)

def atCell (ω : m.Rows n) (a b : Fin (2^128)) :=
  m.book.gate n (m.book.space.cell n ω (a,b))

theorem cell_layer (ω : m.Rows n) (a b : Fin (2^128)) :
    (m.atCell n ω a b).Δ = m.delta n ω := by
  have h := (m.book.space.location n ω (a,b)).1
  exact congrArg (fun e : m.book.space.Exterior n =>
    (m.data e.1).layer (m.plan e.1) (m.options e.1) (m.opening e.1)) h

theorem cell_key (ω : m.Rows n) (a b : Fin (2^128)) :
    (m.atCell n ω a b).sk = key a b :=
  congrArg secret (m.book.space.location n ω (a,b)).2

theorem cell_destination (ω : m.Rows n) (a b : Fin (2^128)) :
    let z := m.book.space.cell n ω (a,b)
    gridDestP (m.delta n) (fun r => r.1.2) (fun r => m.tree r.1.1) (fun _ => Desk.labels)
      (m.atCell n) ω a b =
      fillFree (m.book.outside z.1) (dest (m.book.schedule n m.tree z.1) z.2.1 z.2.2) := by
  intro z
  obtain ⟨ext,col⟩ := m.book.space.location n ω (a,b)
  have hj : z.1.2.1 = (a,b) := col
  have eq := m.book.grid_fill n m.tree (m.delta n) (fun r => r.1.2)
    (fun r => m.tree r.1.1) (m.atCell n) z ω (m.cell_layer n ω a b).symm
    (congrArg Prod.snd ext.symm) (congrArg (fun e => m.tree e.1) ext.symm)
    (by rw [hj] <;> rfl)
  rw [hj] at eq
  exact eq

#print axioms cell_layer
#print axioms cell_key
#print axioms cell_destination
end Common
#print axioms Space.mean
end
end Uniform2752.Reader.Prep.Measure

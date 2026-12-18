import Uniform2754TransportBottomDriverStrike
import Alias29ColumnPotential
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A D : Type} {n : ℕ}

variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
    (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset

def fair (n : ℕ) : Law (Tape n) :=
  ⟨
  fun _ => (Fintype.card (Tape n) : ℚ)⁻¹,
  fun _ => inv_nonneg.mpr (Nat.cast_nonneg _),
  by
    have hp : (0:ℚ) < Fintype.card (Tape n) := Nat.cast_pos.mpr Fintype.card_pos
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']⟩

theorem fair_ev (f : Tape n → ℚ) :
    (fair n).ev f = (∑ d, f d) / Fintype.card (Tape n) := by
  simp only [Law.ev,fair,div_eq_mul_inv,mul_comm,←sum_mul]

theorem surv_nn (j : ℕ) : 0 ≤ survival w a u draw s pg g d j ∧ survival w a u draw s pg g d j ≤ 1 := by
  unfold survival flag
  split <;> decide

theorem fresh_output (i : Fin n) :
    (fair n).ev (fun d => survival w a u draw s pg g d i.val) -
      (fair n).ev (fun d => survival w a u draw s pg g d (i.val+1)) ≤
    (fair n).ev (fun d => survival w a u draw s pg g d i.val * Menu.m) := by
  rw [←Short2755.Primary.RootGame.sub,fair_ev,fair_ev]
  simp only [delta]
  exact div_le_div_of_nonneg_right
    (active_loss i w a (fun t => survival w a u draw s pg g t i.val)
      (fun t => (surv_nn w a u draw s pg g t i.val).1)
      (fun t => preserved w a u draw s pg g t i)
      (fun t => strike w a u draw s pg g t i) (fun t => predict w a u draw s pg g t i))
    (Nat.cast_nonneg _)

#print axioms fresh_output
end
end Uniform2754.Compiler.Tape

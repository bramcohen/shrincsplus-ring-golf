import Uniform2754TransportBottomDriverTapePrice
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
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open scoped ENNReal
def singleDraw : Law Menu.Answer := ⟨fun _ => (2^256:ℚ)⁻¹,fun _ => by positivity,by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num⟩

theorem average_swap (i : Fin n) (f : Tape n → ℝ≥0∞) :
    avg (fair n) f = avg (fair n) (fun t => avg singleDraw (fun z => f (Function.update t i z))) := by
  have h : avg (fair n) f = avg (fair n) (fun t => avg singleDraw (fun _ => f t)) := by
    simp only [avg_const]
  rw [h]
  let F := fun p : Tape n × Menu.Answer => f p.1 * ENNReal.ofReal (singleDraw.wt p.2 : ℝ) *
    ENNReal.ofReal ((fair n).wt p.1 : ℝ)
  have e := Equiv.sum_comp (show Tape n × Menu.Answer ≃ Tape n × Menu.Answer from
      ⟨swap i,swap i,undo i,undo i⟩) F
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  simp only [avg,sum_mul]
  exact e.symm

theorem average_flag (q : Query) :
    avg singleDraw (fun z => ENNReal.ofReal (flag (protectedHit w a q z):ℝ)) ≤
      ENNReal.ofReal (Menu.m:ℝ) := by
  rw [avg_nonneg _ _ (by intro i; unfold flag; split <;> decide)]
  apply ENNReal.ofReal_le_ofReal
  apply Rat.cast_le.mpr
  have h := raw_flag w a q
  rw [div_eq_mul_inv,mul_comm,mul_sum] at h
  exact h
#print axioms average_flag
end
end Uniform2754.Compiler.Tape

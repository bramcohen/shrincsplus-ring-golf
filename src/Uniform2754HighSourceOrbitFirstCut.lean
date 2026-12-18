import Uniform2754HighSourceOrbitFirstAverage
import Uniform2754HighSourceOrbitFirstTrace
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open Return

theorem cutSum (k : Fin 3) (Q : Ticket → Prop) (B : ℕ) (A : Site → ℚ) :
    avg (fun x => Masks.ind (Q x)*A ((Event.path k x).site B)) =
    ∑ y, atPin k Q B y*A y := by
  unfold atPin probability
  simp_rw [mul_comm (avg _) (A _),←Return.avgMultiple,←Return.avgSeries]
  congr 1
  funext x
  by_cases h : Q x <;> simp [Masks.ind,h]

theorem cutWord (k : Fin 3) {Q : Ticket → Prop} (B : ℕ) (bs : List Bool)
    (t : ℕ) (v : Exposed k t Q) (h : t+11 ≤ B) (endTime : B+bs.length≤46)
    (A : Site → ℚ) (nn : ∀ y,0≤A y) :
    avg (fun x => Masks.ind (Q x ∧ turns x B bs)*A ((Event.path k x).site B)) ≤
      probability Q / 2^bs.length * ((∑ y,A y)/2048) := by
  rw [cutSum,←mul_div_assoc,←div_mul_eq_mul_div,mul_sum]
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (nn y)
  have z := eachWord (c:=B) v y bs endTime
  have eq : atPin k (fun x => Q x ∧ turns x B bs) B y = probability (word k Q B y bs) := by
    unfold atPin
    congr 1
    funext x
    rw [readWord]
    exact propext (by tauto)
  rw [eq]
  rw [show multiplier t B=1/2048 by
    unfold multiplier
    rw [show t-B=0 by omega,show min 11 (B-t)=11 by omega]
    norm_num] at z
  rw [div_right_comm,le_div_iff₀ (by positivity)]
  simpa only [mul_one_div] using z
#print axioms cutWord
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

import Uniform2754ChainWarmProofTraceLagHornerFix
import Uniform2754ChainWarmProofTraceLagHornerSelect
namespace WarmCore.Intake.Light.Lag.Horner.Choice
open Finset Polynomial
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000

theorem filter_congr {G g u b : ℕ} {R : Type} [CommSemiring R] {f F : ℕ → ℕ → ℕ → R}
    (h : ∀ z ≤ G, ∀ w ≤ g, z+w ≤ b → b-(z+w) ≤ u →
      f z w (b-(z+w)) = F z w (b-(z+w))) :
    filtered G g u b f = filtered G g u b F := by
  unfold filtered choices
  apply sum_congr rfl
  intro z hz
  congr 1
  apply sum_congr rfl
  intro w hw
  dsimp only
  split
  · next g => rw [h z (by simpa using hz) w (by simpa using hw) g.1 g.2]
  · rfl

theorem filter_scale {G g u b : ℕ} {R : Type} [CommSemiring R] (r : R) (f : ℕ → ℕ → ℕ → R) :
    r*filtered G g u b f = filtered G g u b (fun z w i => r*f z w i) := by
  simp only [filtered,choices,Finset.mul_sum]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro w _
  split <;> ring

theorem late_eq (x y q count i g F G u c m h a d : ℕ) (hf : F ≤ i) (hg : G ≤ g)
    (balance : q=count+i+g+(u+c+m)) :
    latePack x y q count i g (c+m) F G m (h+a) h d =
      flagged i F h (fun r f =>
        (y+4*x)^f*(y+2*x)^(r-f)*
          fixedLate (1+x) (1+2*x) (1+4*x) (decide (d≤1)) a g G u c m) := by
  rw [latePack,show q-(count+i+g)=u+c+m by omega,isolate,flagged]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  dsimp only
  split
  · next hk0 =>
    congr 1
    rw [fixedLate,filter_scale]
    apply filter_congr
    intro z hz w hw ha hb
    rw [if_pos (by constructor <;> omega),fingerprint,cost]
    let j := a-(z+w)
    let N := g-(z+w)+(u+c+m-j)
    have hN : q-(count+(h+a))-(i-h)=N := by unfold N j;omega
    rw [hN]
    rw [old]
    simp only [decide_eq_true_eq]
    rw [show N=g-(z+w)+(u+c+m-(a-(z+w))) by rfl]
    ring
  · rfl

#print axioms late_eq

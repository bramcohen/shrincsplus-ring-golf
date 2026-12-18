import Uniform2754ChainWarmProofTraceLagHornerState
namespace WarmCore.Intake.Light.Lag.Horner.Choice
open Finset Polynomial
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
variable {R : Type} [CommSemiring R]

theorem zeroBelow (x : R) : Below 0 x := ⟨x,by simp⟩

theorem single (i n : ℕ) (h : i ≤ n) (f : ℕ → R) :
    Below (f i) (∑ j ∈ range (n+1), f j) := by
  exact ⟨_,(Finset.add_sum_erase _ f (mem_range.mpr (by omega : i<n+1))).symm⟩

def filtered (G g u b : ℕ) (f : ℕ → ℕ → ℕ → R) :=
  choices G 4 fun z => choices g 2 fun w =>
    if z+w ≤ b ∧ b-(z+w) ≤ u then
      (u.choose (b-(z+w)):R)*f z w (b-(z+w))
    else 0

theorem filtered_bound (G g u b : ℕ) (B r : R) (f F : ℕ → ℕ → ℕ → R)
    (h : ∀ z ≤ G, ∀ w ≤ g, ∀ i ≤ u, Below (r*f z w i) (F z w i)) :
    Below ((B^b*r)*filtered G g u b f)
      (choices G (4*B) fun z => choices g (2*B) fun w => choices u B (F z w)) := by
  unfold filtered choices
  rw [Finset.mul_sum]
  apply sum
  intro z hz
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  apply sum
  intro w hw
  dsimp only
  split
  · next h₁ =>
    let i := b-(z+w)
    have hi : i ≤ u := h₁.2
    have hb : b=z+w+i := by unfold i;omega
    let s := ((G.choose z:R)*(4*B)^z)
    let t := ((g.choose w:R)*(2*B)^w)
    let v := ((u.choose i:R)*B^i)
    apply trans _ (mulLeft (mulLeft (single i u hi (fun i => (u.choose i:R)*B^i*F z w i)) t) s)
    apply trans _ (mulLeft (mulLeft (mulLeft (h z (by simpa using hz) w (by simpa using hw) i hi) v) t) s)
    refine ⟨0,?_⟩
    change _ = B^b*r*(_*(_*((u.choose i:R)*f z w i)))+0
    unfold s t v
    rw [hb]
    ring
  · simp only [mul_zero]
    exact zeroBelow _

#print axioms filtered_bound

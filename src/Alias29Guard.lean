import Alias29Clip
import Alias29Owners
namespace Short2755.Primary.RootGame.Alias29
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset Moment
noncomputable section
set_option maxHeartbeats 9000000

variable {I : Type} [Fintype I] (μ : Law I)

def guardCost (g : I → ℚ) (w x y : ℚ) (i : I) :=
  x*g i - y*g i + (y*g i)^2*w/(4*width)

theorem integrate (g : I → ℚ) (w x y : ℚ) :
    μ.ev (guardCost g w x y) = μ.ev g * (x-y) +
        (μ.ev fun i => (g i)^2) * w / (4*width) * y^2 := by
  have e : guardCost g w x y = fun i =>
      (x-y)*g i + (y^2*w/(4*width))*(g i)^2 := by
    funext i
    unfold guardCost
    ring
  rw [e,RootGame.add,RootGame.mul,RootGame.mul]
  ring

/-- A single retained fraction for every continuation of the prefix.
The input moments may overestimate the two true conditional moments. -/
theorem guardChoice (g : I → ℚ) (w x M D : ℚ)
    (hg : ∀ i, 0 ≤ g i) (hw : 0 ≤ w) (hx : 0 ≤ x)
    (hm : μ.ev g ≤ M) (hd : (μ.ev fun i => (g i)^2) * w / (4*width) ≤ D) :
    (∀ i, 0 ≤ keep M D x * g i ∧ keep M D x * g i ≤ x * g i) ∧
    μ.ev (guardCost g w x (keep M D x)) ≤ quote M D x := by
  have hM : 0 ≤ M := le_trans (sum_nonneg fun i _ => mul_nonneg (μ.pos i) (hg i)) hm
  have hs : 0 ≤ μ.ev (fun i => (g i)^2) :=
    sum_nonneg fun i _ => mul_nonneg (μ.pos i) (sq_nonneg _)
  have hD := le_trans (div_nonneg (mul_nonneg hs hw) (by decide +kernel : 0 ≤ 4*width)) hd
  obtain ⟨lo,hi,_⟩ := spec hM hD hx
  refine ⟨fun i => ⟨mul_nonneg lo (hg i),mul_le_mul_of_nonneg_right hi (hg i)⟩,?_⟩
  rw [integrate,quote]
  exact add_le_add (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hi))
    (mul_le_mul_of_nonneg_right hd (sq_nonneg _))

theorem terminalPrice {m d x : ℚ} (hm : 0 ≤ m) (_hd : 0 ≤ d) (_hx : 0 ≤ x) :
    quote m d x = x*(if 2*(d*x) ≤ m then d*x else m-m^2/(4*(d*x))) := by
  unfold quote keep
  rw [←mul_assoc]
  split
  · ring
  · rename_i h
    have hn : d ≠ 0 := by intro e; simp [e,hm] at h
    have hp : x ≠ 0 := by intro e; simp [e,hm] at h
    field_simp
    ring
#print axioms guardChoice
#print axioms terminalPrice
end
end Short2755.Primary.RootGame.Alias29

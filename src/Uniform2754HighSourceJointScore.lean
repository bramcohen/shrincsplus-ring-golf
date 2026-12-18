import Uniform2754HighSourceJointPacked
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000
def score (u : Joint.Query) (p : ℕ → ℚ) (P : Grid) :=
  ∑ f ∈ range (u.total+1), p (f+u.extra) *
    ∑ d ∈ range (u.total-f+1),
      ((u.total-f).descFactorial d : ℚ) / 2048^d * priceAt P u.grant u.lag u.floorAge f d



theorem priceNN {P : Grid} (ok : Joint.valid P) {x : Grant} (hx : x.ok) (lag r f d : ℕ) :
    0 ≤ priceAt P x lag r f d := by
  have a := priceMono (P:=fun _ _ _ _ => 0) x hx lag r f d (fun h y i j _ => ok h y i j)
  simpa [priceAt,Return.contract,shifted,term] using a

theorem scoreMono (u : Joint.Query) (hu : u.grant.ok) {p q : ℕ → ℚ} {P G : Grid}
    (pp : ∀ f, 0≤p f) (va : Joint.valid P) (pq : ∀ f, p f ≤ q f)
    (pg : ∀ h y i j, i+j≤4 → P h y i j ≤ G h y i j) :
    score u p P ≤ score u q G := by
  unfold score
  apply sum_le_sum
  intro f _
  apply mul_le_mul (pq _)
  · apply sum_le_sum
    intro d _
    exact mul_le_mul_of_nonneg_left (priceMono u.grant hu _ _ _ _ pg) (by positivity)
  · exact sum_nonneg (fun d _ => mul_nonneg (by positivity) (priceNN va hu _ _ _ _))
  exact (pp _).trans (pq _)

theorem scaledScore (u : Joint.Query) (p : ℕ → ℚ) (P : Grid) (a b : ℚ) :
    score u (fun i => a*p i) (Joint.scale b P) = (a*b)*score u p P := by
  unfold score
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  rw [mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro d _
  rw [rescale]
  ring

theorem roundedScore (u : Joint.Query) (hu : u.grant.ok) {p q : ℕ → ℚ} {P G : Grid}
    (pp : ∀ f, 0≤p f) (va : Joint.valid P)
    (pq : ∀ f, p f ≤ factor13*q f)
    (pg : ∀ h y i j, i+j≤4 → P h y i j ≤ factor13^2*G h y i j)
    {v : ℚ} (nv : 0≤v) (bound : score u q G ≤ Joint.transfer*v) :
    score u p P ≤ (1025:ℚ)/1024 * v := by
  apply scaleRoom _ bound nv
  have a := scoreMono u hu (P:=P) (G:=Joint.scale (factor13^2) G) pp va pq pg
  rw [scaledScore,←pow_succ'] at a
  exact a
#print axioms roundedScore
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return

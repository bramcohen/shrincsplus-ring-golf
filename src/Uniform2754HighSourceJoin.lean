import Uniform2754HighSourceRound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
open Finset
noncomputable section
set_option maxHeartbeats 2600000
structure Query where
  lag : ℕ
  floorAge : ℕ
  total : ℕ
  extra : ℕ
  grant : Grant

def contract (u : Query) (p : ℕ → ℚ) (P : Grid) :=
  ∑ f ∈ range (u.total+1), p (f+u.extra) *
    ∑ d ∈ range (u.total-f+1),
      ((u.total-f).descFactorial d : ℚ) / 2048^d * value P u.grant u.lag u.floorAge f d

def valid (P : Grid) := ∀ h y i j, 0 ≤ P h y i j

theorem nonnegValue {P : Grid} (ok : valid P) {x : Grant} (hx : x.ok) (lag r f d : ℕ) :
    0 ≤ value P x lag r f d := by
  have a := valueMono (P:=fun _ _ _ _ => 0) x hx lag r f d (fun h y i j _ => ok h y i j)
  simpa [value,term] using a

theorem contractMono (u : Query) (hu : u.grant.ok) {p q : ℕ → ℚ} {P G : Grid}
    (pp : ∀ f, 0≤p f) (va : valid P) (pq : ∀ f, p f ≤ q f)
    (pg : ∀ h y i j, i+j≤4 → P h y i j ≤ G h y i j) :
    contract u p P ≤ contract u q G := by
  unfold contract
  apply sum_le_sum
  intro f _
  apply mul_le_mul (pq _)
  · apply sum_le_sum
    intro d _
    exact mul_le_mul_of_nonneg_left (valueMono u.grant hu _ _ _ _ pg) (by positivity)
  · exact sum_nonneg (fun d _ => mul_nonneg (by positivity) (nonnegValue va hu _ _ _ _))
  exact (pp _).trans (pq _)

theorem scaledContract (u : Query) (p : ℕ → ℚ) (P : Grid) (a b : ℚ) :
    contract u (fun i => a*p i) (scale b P) = (a*b)*contract u p P := by
  unfold contract
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  rw [mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro d _
  rw [scaledValue]
  ring

theorem roundedContract (u : Query) (hu : u.grant.ok) {p q : ℕ → ℚ} {P G : Grid}
    (pp : ∀ f, 0≤p f) (va : valid P)
    (pq : ∀ f, p f ≤ factor13*q f)
    (pg : ∀ h y i j, i+j≤4 → P h y i j ≤ factor13^2*G h y i j)
    {v : ℚ} (nv : 0≤v) (bound : contract u q G ≤ transfer*v) :
    contract u p P ≤ (1025:ℚ)/1024 * v := by
  apply scaleRoom _ bound nv
  have a := contractMono u hu (P:=P) (G:=scale (factor13^2) G) pp va pq pg
  rw [scaledContract,←pow_succ'] at a
  exact a
#print axioms roundedContract
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint

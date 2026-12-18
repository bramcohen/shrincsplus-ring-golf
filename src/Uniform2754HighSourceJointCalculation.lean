import Uniform2754HighSourceJointScore
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Contacts Batch Finset _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
noncomputable section
set_option maxHeartbeats 2100000

variable {f : FrameOf} {k : Fin 3} {t : ℕ}
abbrev Programs (f : FrameOf) (k : Fin 3) (t : ℕ) (u : Joint.Query) :=
    ∀ a d : ℕ, ∀ s e, Choices s f k t u.lag e

def incoming (u : Joint.Query) (p : ℕ → ℚ) (C : Programs f k t u) :=
  ∑ a ∈ range (u.total+1), p (a+u.extra) *
    ∑ d ∈ range (u.total-a+1),
      ((u.total-a).descFactorial d : ℚ) / 2048^d *
        ∑ e ∈ Joint.terms.toFinset, collect u.floorAge (fun s => (C a d s e).actual)

def controlled (u : Joint.Query) (C : Programs f k t u) (P : Grid) :=
  ∀ a d, a+d≤u.total → ∀ s e, e ∈ Joint.terms.toFinset → (s=.full ∨ u.floorAge=0) →
    (C a d s e).remaining ≤ shifted P u.grant a d e

theorem calculation (u : Joint.Query) (p : ℕ → ℚ) (C : Programs f k t u) (P : Grid)
    (pp : ∀ a, 0≤p a) (h : controlled u C P) : incoming u p C ≤ score u p P := by
  unfold incoming score
  apply sum_le_sum
  intro a ha
  apply mul_le_mul_of_nonneg_left _ (pp _)
  apply sum_le_sum
  intro d hd
  rw [mem_range] at ha hd
  exact mul_le_mul_of_nonneg_left (byStops u.floorAge a d P u.grant (C a d)
    (h a d (by omega))) (by positivity)

theorem finalCalculation (u : Joint.Query) (C : Programs f k t u) (hu : u.grant.ok)
    {p q : ℕ → ℚ} {P G : Grid} (pp : ∀ a, 0≤p a) (h : controlled u C P)
    (va : Joint.valid P) (pq : ∀ a, p a ≤ factor13*q a)
    (pg : ∀ a y i j, i+j≤4 → P a y i j ≤ factor13^2*G a y i j)
    {v : ℚ} (nv : 0≤v) (bound : score u q G ≤ Joint.transfer*v) :
    incoming u p C ≤ (1025:ℚ)/1024 * v :=
  (calculation u p C P pp h).trans (roundedScore u hu pp va pq pg nv bound)
#print axioms finalCalculation
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return

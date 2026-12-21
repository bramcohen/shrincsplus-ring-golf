import Uniform2754ChainPrefixProofShift

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 11000

variable {n b u : ℕ} {g : Fin n → Status} {w : Window} {r : Fin n → Choice}

def fullRadius : Status → ℕ
  | .released _ _ rad _ => rad
  | _ => 1

def FullTag (b : ℕ) (g : Fin n → Status) (w : Window) :=
  ∀ j, ageAt b (g j) = 1 → fullRadius (g j) ≤ budget w.tx

theorem radius_budget (r : Fin n → Choice) (j : Fin n) :
    (r j).radius ≤ budget (codeOf r) := by
  have a := (allPaid (r j)).1
  by_cases f : has r 4
  · simp [codeOf,budget,f]; omega
  have no4 : (r j).radius ≠ 4 := fun h => f ⟨j,h⟩
  by_cases t : has r 2
  · simp [codeOf,budget,f,t]; omega
  have no2 : (r j).radius ≠ 2 := fun h => t ⟨j,h⟩
  simp [codeOf,budget,f,t]
  omega

theorem full_shift (f : Flow b u g r) (w : Window) :
    FullTag (b+1) (updated b g r)
      (move w (Fintype.card (Fin n)) (engaged r).card (stays r) (codeOf r)) := by
  intro j v
  rw [sameAge f] at v
  obtain ⟨s,d⟩ := (f.recent j).mp v
  simp only [updated,afterwards,Status.after,s,d,Bool.false_eq_true,if_false,fullRadius]
  exact radius_budget r j

#print axioms full_shift
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed

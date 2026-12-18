import Uniform2754HighSourceCoefficient
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
open Finset
set_option maxHeartbeats 2800000
abbrev Tri := ℕ × ℕ × ℕ
def single (z : Tri) : Row := fun i j l => if z=(i,j,l) then 1 else 0
def fetch (r : Row) (z : Tri) := r z.1 z.2.1 z.2.2

theorem depends (zs : List Offer) (r s : Row)
    (e : ∀ i j l : ℕ, i+j+l≤zs.length → r i j l=s i j l) :
    polynomial zs r = polynomial zs s := by
  induction zs generalizing r s with
  | nil => exact e _ _ _ le_rfl
  | cons z zs ih =>
    simp only [List.length_cons] at e
    rw [polynomial,polynomial,
      ih r s (fun i j l h => e _ _ _ (by omega)),
      ih (fun i j l => r (i+1) j l) (fun i j l => s (i+1) j l) (fun i j l h => e _ _ _ (by omega)),
      ih (fun i j l => r i (j+1) l) (fun i j l => s i (j+1) l) (fun i j l h => e _ _ _ (by omega)),
      ih (fun i j l => r i j (l+1)) (fun i j l => s i j (l+1)) (fun i j l h => e _ _ _ (by omega))]

theorem sumPoly (zs : List Offer) (u : Finset Tri) (r : Tri → Row) :
    polynomial zs (fun i j l => ∑ z ∈ u, r z i j l) =
      ∑ z ∈ u, polynomial zs (r z) := by
  induction zs generalizing r with
  | nil => rfl
  | cons z zs ih =>
    simp only [polynomial,ih,mul_sum,sum_add_distrib]

theorem dot (zs : List Offer) (sz : zs.length≤3) (r : Row) :
    polynomial zs r = ∑ z ∈ terms.toFinset, fetch r z * polynomial zs (single z) := by
  let f := fun z i j l => fetch r z * single z i j l
  have p (i j l : ℕ) (u : i+j+l ≤ zs.length) :
      r i j l = ∑ z ∈ terms.toFinset, f z i j l := by
    have mem : (i,j,l) ∈ terms.toFinset := by
      simp [terms]
      omega
    rw [sum_eq_single_of_mem (i,j,l) mem]
    · simp [f,single,fetch]
    intro z _ e
    simp [f,single,e]
  rw [depends zs r _ p,sumPoly]
  apply sum_congr rfl
  intro z _
  exact linear zs (fetch r z) (single z)

theorem tripleDot (lag r : ℕ) (u : Row) :
    triplePoly lag r u = ∑ z ∈ terms.toFinset, fetch u z * triplePoly lag r (single z) := by
  unfold triplePoly
  dsimp
  by_cases e : r=0
  · simp only [if_pos e,mul_add,sum_add_distrib]
    exact congrArg₂ (·+·) (dot _ (by simp) _) (congrArg₂ (·+·) (dot _ (by simp) _) (dot _ (by simp) _))
  simp only [if_neg e,add_zero]
  exact dot _ (by simp) _
#print axioms tripleDot
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint

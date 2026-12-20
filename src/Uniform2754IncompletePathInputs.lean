import Uniform2754IncompletePathCoordinate
import Alias29ContactsScale
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.PathBill
open Finset Contacts
open scoped Classical
noncomputable section

variable {A : Type} [Fintype A] [Nonempty A]

def digitMass (d : A → Fin 16) (j : Fin 16) :=
  avg (fun x => Masks.ind (d x = j))

omit [Nonempty A] in
theorem tieMass (d : A → Fin 16) :
    avg (fun x => avg (fun y => Masks.ind (d x = d y))) = ∑ j, digitMass d j ^ 2 := by
  have eq (x y : A) : Masks.ind (d x = d y) =
      ∑ j, Masks.ind (d x = j) * Masks.ind (d y = j) := by
    rw [sum_eq_single (d x)]
    · simp [Masks.ind,eq_comm]
    · intro j _ ne
      simp [Masks.ind,Ne.symm ne]
    simp
  simp_rw [eq,avgSeries,avgTimes]
  apply sum_congr rfl
  intro j _
  unfold digitMass
  rw [sq]
  simp_rw [mul_comm (Masks.ind _),avgTimes]

theorem orderMass (d : A → Fin 16) :
    avg (fun x => avg (fun y => Masks.ind (d x ≤ d y))) =
      (1 + ∑ j, digitMass d j ^ 2)/2 := by
  have swap : avg (fun x => avg (fun y => Masks.ind (d y ≤ d x))) =
      avg (fun x => avg (fun y => Masks.ind (d x ≤ d y))) := by
    unfold avg
    rw [←sum_div,←sum_div,sum_comm]
  have eq (x y : A) : Masks.ind (d x ≤ d y) + Masks.ind (d y ≤ d x) =
      1 + Masks.ind (d x = d y) := by
    rcases lt_trichotomy (d x) (d y) with h|h|h
    · simp [Masks.ind,h.le,h.not_ge,h.ne]
    · simp [Masks.ind,h]
    simp [Masks.ind,h.le,h.not_ge,h.ne']
  have u := congrArg (fun f : A → A → ℚ => avg (fun x => avg (f x)))
    (funext (fun x => funext (eq x)))
  simp only [avgPlus,avgConst,swap,tieMass] at u
  linarith

#print axioms orderMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.PathBill

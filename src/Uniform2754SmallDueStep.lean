import Uniform2754SmallDueCapacity
import Uniform2754SmallDueShare
import Alias29ContactsPairReplay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 16000
variable {q u b : ℕ} {w : Window} {g : Fin q → Status} {p : Pick (Fin q)}

theorem liveLoad (r : FullFits b g w) (h : weight g u b p ≠ 0) :
    w.k + w.x + load p false + load p true ≤ q := by
  have z : (atAge b g 0).card + (atAge b g 1).card + load p false + load p true ≤
      (univ : Finset (Fin q)).card := by
    simp only [atAge,load,card_eq_sum_ones,sum_filter,←sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases l : ageAt b (g j)=0
    · simp [l,validOff h _ ((legalAge (r.reach.1 j)).1.mp l)]
    by_cases t : ageAt b (g j)=1
    · have y : p j=none := by
        cases e : p j
        · rfl
        apply False.elim;apply h
        apply prod_eq_zero (mem_univ j)
        rw [e]
        cases m : g j with
        | centered | pending => simp [m,ageAt] at t
        | released a i rad mark =>
          rw [m] at t
          change min 4 (b-a)=1 at t
          simp [Status.live,sideRate,Status.rate,enter,show b-a≤1 by omega]
      simp [y,t]
    cases e : p j with
    | none => simp [l,t]
    | some x => cases x <;> simp [l,t]
  rw [card_univ,Fintype.card_fin,r.k] at z
  have := r.x
  omega


def tariff (u b q : ℕ) (w : Window) (i j : Bool) (F : Scalar) (e l : ℕ) :=
  if w.k+w.x+e+l ≤ q then
    max 0 (shared u b q (clip w) i j (fun a => if a then l else e)
      (rebuild w q (w.k+e+l) F))
  else 0

def charge (u b q : ℕ) (w : Window) (i j : Bool) (F : Scalar) :=
  row q (capBase w u b q) (capCode w u b q) (den u b) (tariff u b q w i j F)

theorem step (h : LegalFits b g w) (hu : Width u) (hb : b < 11)
    (i j : Bool) {L : Local (Fin q)} {F : Scalar}
    (next : ∀ i j g w, LegalFits (b+1) g w → L i j g ≤ F i j w) :
    avg (fun x => linear u b x defer L i j g) ≤ charge u b q w i j F := by
  have c := capacity h.toFullFits hu hb
  simp only [Fintype.card_fin] at c
  refine stepBound q _ _ _ _ g u b L i j c ?_ ?_
  · intro p v
    have m := liveLoad h.toFullFits v
    have r : populationSize w.k (load p) ≤ Fintype.card (Fin q) := by
      rw [Fintype.card_fin,populationSize];omega
    refine (fullShare (L:=L) (F:=F) h i j v r (fun i j g _ _ z => next i j g _ z)).trans ?_
    have eq : (fun a : Bool => if a then load p true else load p false) = load p := by
      funext a;cases a <;> rfl
    rw [tariff,if_pos m,eq,Fintype.card_fin]
    exact le_max_right ..
  intro e l
  unfold tariff
  split
  · exact le_max_left ..
  exact le_rfl
#print axioms step
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty

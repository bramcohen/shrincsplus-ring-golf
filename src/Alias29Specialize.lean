import Alias29QuickGrid
namespace Short2755.Primary.RootGame.Alias29.Paths
open _root_.Alias29.CDF _root_.Alias29.Transform
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
def specialized (b v x y z w : ℕ) (e : Atom) :=
  let u := restrictTo b e (tuple4 x y z w)
  let A := cnt b (u 0) (u 1) (u 2) (u 3) * (e.copies * v^e.stay)
  let n := cap b+1
  match e.visit with
  | 0 => if n ≤ x then A else 0
  | 1 => if n ≤ y then A else 0
  | 2 => if n ≤ z then A else 0
  | 3 => if n ≤ w then A else 0
  | _ => A
theorem visit_iff (b : ℕ) (t : Quad) (e : Atom) (i : Fin 4) (h : e.visit = i.val) :
    visits b e t ↔ cap b+1 ≤ t i := by
  refine ⟨fun f => f i h,fun g j hj => ?_⟩
  rw [show j = i from Fin.ext (hj.symm.trans h)]
  exact g
theorem specialized_eq (b v x y z w : ℕ) (e : Atom) :
    specialized b v x y z w e = fastRow b v x y z w e := by
  let t := tuple4 x y z w
  unfold specialized fastRow
  by_cases h : e.visit < 4
  · have u := visit_iff b t e ⟨e.visit,h⟩ rfl
    simp only [t] at u
    simp only [u]
    generalize hv : e.visit = j at *
    interval_cases j <;> rfl
  · have u : visits b e t := fun i hi => by omega
    simp only [t] at u
    simp only [if_pos u]
    generalize hv : e.visit = j at *
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 4 ≤ j by omega)
    rw [hi,Nat.add_comm 4 i]
    rfl
def specializedList (b v x y z w : ℕ) (l : List Atom) :=
  (l.map (specialized b v x y z w)).sum
theorem specializedList_eq (b v x y z w : ℕ) (l : List Atom) :
    specializedList b v x y z w l = fastList b v x y z w l := by
  rw [specializedList,fastList,funext (specialized_eq b v x y z w)]
#print axioms specializedList_eq
end Short2755.Primary.RootGame.Alias29.Paths

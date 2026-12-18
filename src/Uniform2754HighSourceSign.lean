import Uniform2754HighSourceClean
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
open Contacts Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2800000
variable (k : Fin 3) (x y : Ticket)
variable {t : Fin 46} {cut : ℕ} {a y : Ticket}
theorem knownSite (k : Fin 3) (e : known t cut y a) (j : ℕ) (le : j≤t.val) :
    (Event.path k y).site j=(Event.path k a).site j := by
  induction j with
  | zero =>
    apply Fin.ext
    have w : y.1.1=a.1.1 := e.1
    change y.1.1.val % Event.width k=a.1.1.val % Event.width k
    rw [w]
  | succ j ih =>
    rw [Path.follows,Path.follows,ih (by omega)]
    exact congrArg _ (show Event.turn y j=Event.turn a j from e.2.1 ⟨j,by omega⟩ le)

theorem knownSibling (k : Fin 3) (e : known t cut y a) (j : ℕ) (lt : j<t.val) :
    Sibling (Event.path k y) j=Sibling (Event.path k a) j := by
  unfold Sibling
  rw [knownSite k e j lt.le]
  exact congrArg (fun b => step _ (!b)) (show Event.turn y j=Event.turn a j from
    e.2.1 ⟨j,by omega⟩ lt)

theorem signFree (k : Fin 3) (x : Ticket) {i d j : ℕ} {z : ℤ}
    (atTime : t.val=i+1+j) (age : j≤1) (left : 0≤z) (right : z≤2)
    (hit : (siblingFrame (Event.path k x) i).atSite j
      ((Event.path k a).site (i+1+j)) (1024+z))
    (e : known t (t.val/4) y a) (prior : d ≤ i) :
    (Sibling (Event.path k y) d=Sibling (Event.path k x) d ∧ Event.digits x d≤Event.digits y d) ↔
    (Sibling (Event.path k a) d=Sibling (Event.path k x) d ∧ Event.digits x d≤Event.digits a d) := by
  rw [knownSibling k e d (by omega)]
  apply and_congr_right
  intro h
  have w : d/4<t.val/4 := by
    by_contra! ne
    exact rankClean k x a (by omega : d < i+1+j) (by omega) age left right hit h
  have eq : Event.digits y d = Event.digits a d := by
    unfold Event.digits Paths.ordinary
    split
    next h =>
      have u : (splitRanks y.2).1 ⟨d/4,h⟩=(splitRanks a.2).1 ⟨d/4,h⟩ :=
        e.2.2 ⟨d/4,h⟩ w
      rw [u]
    rfl
  rw [eq]
#print axioms signFree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck

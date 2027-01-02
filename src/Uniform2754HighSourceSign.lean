import Uniform2754HighSourceSeam
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
open Contacts Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2800000
section
variable (k : Fin 3) (x y : Ticket)

theorem sendGap (d : ℕ) (e : Sibling (Event.path k y) d=Sibling (Event.path k x) d) :
    ∃ v : ℤ, -2≤v ∧ v≤2 ∧ Geometry.same v
      (((Event.path k y).site (d+1)).val - ((Event.path k x).site (d+1)).val : ℤ) := by
  refine ⟨2*((Event.path k y).dir d).toNat-2*((Event.path k x).dir d).toNat,?_⟩
  have f := congrArg Fin.val e
  rw [Path.follows,Path.follows]
  cases a : (Event.path k x).dir d <;> cases b : (Event.path k y).dir d <;>
    simp [Sibling,a,b,step,Geometry.same] at f ⊢ <;> omega

theorem rankClean {i d j : ℕ} {z : ℤ} (prior : d < i+1+j)
    (word : d/4=(i+1+j)/4) (age : j≤1) (left : 0≤z) (right : z≤2)
    (hit : (siblingFrame (Event.path k x) i).atSite j
      ((Event.path k y).site (i+1+j)) (1024+z)) :
    Sibling (Event.path k y) d ≠ Sibling (Event.path k x) d := by
  intro e
  obtain ⟨v,l,u,w⟩ := sendGap k x y d e
  let t := i+1+j-(d+1)
  have a := physicalGap (Event.tapes k (fun _ : Unit => y)) (Event.path k x) (d+1) t () w
  rw [show d+1+t=i+1+j by unfold t;omega] at a
  obtain ⟨m,eq,s,h,_⟩ := gapBound a l u
  have b : size t ≤ 4 := size_mono (show t≤2 by unfold t;omega)
  let X := Event.path k x
  obtain ⟨r,g,c,f⟩ := tapeReach X.site X.dir X.follows (i+1) j
  rw [X.follows i] at f
  unfold siblingFrame FrameOf.atSite Sibling orient at hit
  simp only [X,Event.tapes,Geometry.same,step] at hit eq f
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp age with q|q <;>
    rw [q] at hit eq f c <;>
    cases a : (Event.path k x).dir i <;>
    simp [a,size] at hit f c eq <;> omega
#print axioms rankClean
end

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

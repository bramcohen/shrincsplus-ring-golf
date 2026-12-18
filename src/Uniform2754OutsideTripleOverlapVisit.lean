import Uniform2754OutsideTripleOverlapBridge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Bridge
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

def Visit (k : Fin 3) (j : ℕ) (x y : Ticket) :=
  (Event.path k x).site j = (Event.path k y).site j ∧
  (Event.path k x).dir j = (Event.path k y).dir j ∧
  (Event.path k x).site (j+1) = (Event.path k y).site (j+1)

variable {k : Fin 3} {s m j n : ℕ} {x y : Ticket}

theorem bridgeVisit (h : fixed k s m x y) (endp : s+m ≤ 44) (j : ℕ) (hj : j < 44)
    (out : j<s ∨ s+m ≤ j) : Visit k j x y := by
  refine ⟨?_,h.1.2.2 ⟨j,hj⟩ out,?_⟩
  · rcases out with l|r
    · exact earlier h endp j l.le
    exact later h j r hj.le
  rcases out with l|r
  · exact earlier h endp (j+1) l
  exact later h (j+1) (by omega) hj

theorem ownerVisit (h : Owner.fixed k m x y) (j : ℕ) (hj : j < 44) (out : m ≤ j) :
    Visit k j x y :=
  ⟨Owner.later h j out hj.le,h.2.1 ⟨j,hj⟩ out,Owner.later h (j+1) (by omega) hj⟩

theorem Visit.used (h : Visit k j x y) (w : Path) {a b : Bucket n} {i : Fin n}
    (ax : a i=x) (by' : b i=y) :
    Used (Event.tapes k a) w j i ↔ Used (Event.tapes k b) w j i := by
  unfold Used
  have e : (Event.tapes k a).pos i j = (Event.tapes k b).pos i j := by
    change (Event.path k (a i)).site j = (Event.path k (b i)).site j
    rw [ax,by',h.1]
  have d : (Event.tapes k a).dir i j = (Event.tapes k b).dir i j := by
    change (Event.path k (a i)).dir j = (Event.path k (b i)).dir j
    rw [ax,by',h.2.1]
  have f : (Event.tapes k a).pos i (j+1) = (Event.tapes k b).pos i (j+1) := by
    change (Event.path k (a i)).site (j+1) = (Event.path k (b i)).site (j+1)
    rw [ax,by',h.2.2]
  rw [e,d,f]

theorem Visit.emitEq (h : Visit k j x y) (w : Path) :
    event (Event.path k x) w j = event (Event.path k y) w j := by
  unfold event
  rw [h.1,h.2.1]

theorem digits (h : (draw k x).2 = (draw k y).2) : Event.digits x = Event.digits y :=
  by
    have e := congrArg Prod.fst h
    exact congrArg Paths.ordinary e

theorem Visit.bidEq (h : Visit k j x y) (eq : (draw k x).2 = (draw k y).2)
    (w : Path) (cap : ℕ) :
    (event (Event.path k x) w j).bid cap (Event.digits x j) =
      (event (Event.path k y) w j).bid cap (Event.digits y j) := by
  rw [h.emitEq w,digits eq]

theorem directIff {a b : Bucket n} (w : Path) (v : ℕ → ℕ)
    (h : ∀ i, Visit k j (a i) (b i)) (eq : ∀ i, (draw k (a i)).2 = (draw k (b i)).2) :
    Direct (Event.tapes k a) w (Event.digits ∘ a) v j ↔
      Direct (Event.tapes k b) w (Event.digits ∘ b) v j := by
  refine or_congr (exists_congr fun i => ?_) (exists_congr fun i => ?_)
  · change (Event.path k (a i)).site (j+1) = _ ↔ (Event.path k (b i)).site (j+1) = _
    rw [(h i).2.2]
  change (Alias29.step ((Event.path k (a i)).site j) (!((Event.path k (a i)).dir j)) = _ ∧
      v j ≤ Event.digits (a i) j) ↔
    (Alias29.step ((Event.path k (b i)).site j) (!((Event.path k (b i)).dir j)) = _ ∧
      v j ≤ Event.digits (b i) j)
  rw [(h i).1,(h i).2.1,digits (eq i)]

#print axioms directIff
#print axioms Visit.used
#print axioms Visit.emitEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Bridge

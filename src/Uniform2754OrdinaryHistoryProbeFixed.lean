import Uniform2754OrdinaryHistoryProbeGeometry
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

set_option maxHeartbeats 240000

variable {n : ℕ} (k : Fin 3) (j : ℕ) (a : Roster n) (w : Panels n)

theorem sameHelperPaths (A B : Bucket n) (h : ∀ i,(A i).1=(B i).1) :
    Event.tapes k A = Event.tapes k B := by
  have eq (x y : Ticket) (e : x.1=y.1) :
      Event.path k x=Event.path k y ∧ Event.turn x=Event.turn y := by
    obtain ⟨u,v⟩ := x
    obtain ⟨l,m⟩ := y
    change u=l at e
    subst u
    exact ⟨rfl,rfl⟩
  have ext (u v : Tapes (Fin n)) (f : u.pos=v.pos) (g : u.dir=v.dir) : u=v := by
    cases u;cases v;congr
  apply ext
  · exact funext (fun i => congrArg Path.site (eq (A i) (B i) (h i)).1)
  exact funext (fun i => (eq (A i) (B i) (h i)).2)

theorem identityReticket (x : Ticket) (u : Vector11) :
    (reticket x u).1=x.1 := by
  unfold reticket
  rfl

theorem sameCenter (x : Ticket) (u : Vector11) :
    Event.path k (reticket x u) = Event.path k x := by
  have e (p q : Ticket) (h : p.1=q.1) : Event.path k p=Event.path k q := by
    obtain ⟨l,v⟩ := p
    obtain ⟨m,w⟩ := q
    change l=m at h
    subst l
    rfl
  exact e (reticket x u) x (identityReticket x u)

theorem sameTerminal (x : Ticket) (u : Vector11) :
    Event.terminal k (reticket x u) = Event.terminal k x := by
  simp only [Event.terminal,Event.last,reread,sameCenter]

theorem fixedPanel :
    fixedTest k j (panelSet a w) ↔ fixedTest k j a := by
  have e := sameHelperPaths k (panelSet a w).1 a.1 (fun h => identityReticket (a.1 h) (fun i => (w i).1 h))
  have c : Event.path k (panelSet a w).2=Event.path k a.2 :=
    sameCenter k a.2 (fun i => (w i).2)
  have t : Event.terminal k (panelSet a w).2 = Event.terminal k a.2 :=
    sameTerminal k a.2 (fun i => (w i).2)
  have f : Event.terminal k ∘ (panelSet a w).1 = Event.terminal k ∘ a.1 :=
    funext (fun h => sameTerminal k (a.1 h) (fun i => (w i).1 h))
  rw [fixedTest,fixedTest,e,c,t,f]


#print axioms fixedPanel
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

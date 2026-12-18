import Uniform2754ChainRepairPhysicalSlot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {H : Type} [DecidableEq H] {V A : Finset H} {t : H → Ticket}
variable {s q z : ℕ} {w : Contacts.Path}
variable {d : Fin 4} {j r g : ℕ} {a : H → Contacts.Path}
inductive Record (H : Type) where
| direct (i : H)
| ordered (ys : List (Finset H)) (b h l : ℕ) (D : Finset H) (xs : Packet H)
deriving DecidableEq

def Record.valid (p : Policy) (r q s : ℕ) (d : Fin 4) (a : H → Contacts.Path) (w : Contacts.Path)
    (A : Finset H) (g : ℕ) : Record H → Prop
  | .direct i => 0<g ∧ i∉A ∧ inGroup (a i) w (s+d.val) 8 0 (width 0)
  | .ordered ys b h l D xs => Trail q s d p a w 1 r g A ys b h l D ∧ legalPacket s d b a w l h D xs

def Record.cost (s : ℕ) (d : Fin 4) : Record H → ℚ
  | .direct _ => 1
  | .ordered _ _ h _ _ xs => ticketCost s d h xs

def grow : Finset H → Packet H → Finset H
  | A,[] => A
  | A,(i,_)::xs => grow (insert i A) xs

def Record.output (A : Finset H) : Record H → Finset H
  | .direct i => insert i A
  | .ordered _ _ _ _ D xs => grow D xs

theorem record {p : Policy} (h : repaired p r q s d a w A g) :
    Pays (Record.valid p r q s d a w A g) (Record.cost s d) := by
  rcases h with ⟨ys,b,v,l,D,u,T,t,z⟩|⟨pos,i,hi,m⟩
  · let F := Record.ordered ys b v l D
    have inj : Function.Injective F := by intro x y e;simp [F] at e;exact e
    refine ⟨T.image F,?_,?_⟩
    · intro x hx
      obtain ⟨j,jm,rfl⟩ := mem_image.mp hx
      exact ⟨⟨u,(t j jm).1⟩,(t j jm).2⟩
    rw [sum_image inj.injOn];exact z
  exact single (.direct i) ⟨pos,hi,m⟩ rfl

variable {c : Fin 4} {p : Policy} {D : Finset H} {l b h : ℕ} {ys : List (Finset H)}

theorem expose {x : Contacts.Path} (lt : d.val<c.val) (sm : j≤7) (m : kept s d j x w) :
    exposed x w s c := by
  rcases m with e|⟨_,e⟩
  · exact earlier (t:=⟨d,j,width j,by omega⟩) lt e
  exact earlier (t:=⟨d,j+1,width j,by omega⟩) lt e

theorem Trail.extend (m : Trail q s d p a w j r g A ys b h l D)
    (lt : d.val<c.val) (paid : ∀ i∈A,exposed (a i) w s c) : ∀ i∈D,exposed (a i) w s c := by
  induction m with
  | done => exact paid
  | @take j r g A U ys b e l D ok zero dis size early real tail ih =>
    refine ih ?_
    intro i hi
    rcases mem_union.mp hi with hm|hm
    · exact paid i hm
    have pos : 0 < g := Nat.pos_of_ne_zero (by intro z;simp [stop,z] at zero)
    have ul := (ok pos).1
    have cap : cut s d≤8 := by unfold cut;split <;> omega
    exact expose lt (by omega : j≤7) (real i hm)

theorem extendPacket {xs : Packet H} (m : legalPacket s d j a w l g A xs)
    (lt : d.val<c.val) (paid : ∀ i∈A,exposed (a i) w s c) :
    ∀ i∈grow A xs,exposed (a i) w s c := by
  induction xs generalizing l g A with
  | nil => exact paid
  | cons y ys ih =>
    obtain ⟨i,k⟩ := y
    cases l with
    | zero => simp [legalPacket] at m
    | succ l =>
      rw [legalPacket] at m
      refine ih m.2.2.2.2.2 ?_
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · have cap : cut s d≤8 := by unfold cut;split <;> omega
        exact expose lt (by have := m.2.2.2.1;omega : k≤7) m.2.2.2.2.1
      exact paid x hx

theorem Record.extend {x : Record H} (m : Record.valid p r q s d a w A g x)
    (lt : d.val<c.val) (paid : ∀ i∈A,exposed (a i) w s c) :
    ∀ i∈x.output A,exposed (a i) w s c := by
  cases x with
  | direct i =>
    rw [Record.valid] at m
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact earlier (t:=⟨d,0,width 0,by decide⟩) lt m.2.2
    exact paid y hy
  | ordered =>
    rw [Record.valid] at m
    exact extendPacket m.2 lt (m.1.extend lt paid)

#print axioms Record.extend
#print axioms record
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid

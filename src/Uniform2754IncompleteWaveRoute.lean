import Uniform2754IncompleteWaveLinked
import Uniform2754IncompleteWaveDesign
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal

structure Itinerary (n : ℕ) where
  first : Leg n
  last : Leg n
  x : Entry n
  y : Entry n

namespace Itinerary
variable {k : Fin 3} {r : Ticket} {b : Bucket n} {B : ℕ} {a : Ending n}
variable (i : Itinerary n)

def own := i.first.early ∪ i.first.late
def late := i.first.late

def weight (B : ℕ) :=
  if B = 28 then i.first.z.weight * i.last.z.weight else i.last.z.weight

def matched (k : Fin 3) (B : ℕ) (r : Ticket) (b : Bucket n) :=
  ∃ a : Ending n, i.x = a.x ∧ i.y = a.y ∧
    ((B = 28 ∧ Linked k r b a i.first i.last) ∨
     (B = 32 ∧ i.first = i.last ∧ Finishes k r b a i.last))

theorem valid (h : i.matched k B r b) :
    i.own.Nonempty ∧ i.late ⊆ i.own ∧ Disjoint i.first.early i.late := by
  obtain ⟨a,_,_,v⟩ := h
  refine ⟨?_,subset_union_right,?_⟩
  · rcases v with ⟨_,_,links,g⟩|⟨_,eq,g⟩
    · rw [own,links.total,g.total]
      exact g.ending.nonempty.mono (subset_union_right.trans subset_union_right)
    rw [own,eq,g.total]
    exact g.ending.nonempty.mono subset_union_right
  rcases v with ⟨_,d,_⟩|⟨_,eq,g⟩
  · exact i.first.disjoint d.valid
  rw [late,eq]
  exact i.last.disjoint g.physical.valid

theorem family (branch : B = 28 ∨ B = 32) (small : n ≤ 28) (reg : Event.regular k b r) :
    ∃ A : Finset (Itinerary n), (∀ i ∈ A, i.matched k B r b) ∧
      1 ≤ ∑ i ∈ A, i.weight B := by
  obtain ⟨a,h⟩ := Ending.existsOfRegular reg
  let _ : DecidableEq (Itinerary n) := Classical.typeDecidableEq _
  rcases branch with rfl|rfl
  · obtain ⟨C,m,le⟩ := cover28 small reg h
    let f := fun z : Leg n × Leg n => Itinerary.mk z.1 z.2 a.x a.y
    have inj : Function.Injective f :=
      fun _ _ eq => congrArg (fun i : Itinerary n => (i.first,i.last)) eq
    refine ⟨C.image f,?_,?_⟩
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      exact ⟨a,rfl,rfl,.inl ⟨rfl,m p hp⟩⟩
    rw [sum_image inj.injOn]
    exact le
  obtain ⟨C,m,le⟩ := cover32 small reg h
  let f := fun l : Leg n => Itinerary.mk l l a.x a.y
  have inj : Function.Injective f := fun _ _ eq => congrArg Itinerary.first eq
  refine ⟨C.image f,?_,?_⟩
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact ⟨a,rfl,rfl,.inr ⟨rfl,rfl,m p hp⟩⟩
  rw [sum_image inj.injOn]
  exact le

def design (k : Fin 3) (branch : B = 28 ∨ B = 32) (small : n ≤ 28) :
    Design (Itinerary n) k n B where
  own := own
  late := late
  weight i := i.weight B
  matchesAt i := i.matched k B
  valid i _ _ h := ⟨(i.valid h).1,(i.valid h).2.1⟩
  cover _ _ reg := family branch small reg

#print axioms design
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

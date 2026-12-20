import Uniform2754IncompleteWaveSnapshot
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
variable {ι : Type} {k : Fin 3} {B : ℕ}

structure Design (ι : Type) (k : Fin 3) (n B : ℕ) where
  own : ι → Finset (Fin n)
  late : ι → Finset (Fin n)
  weight : ι → ℚ≥0
  matchesAt : ι → Ticket → Bucket n → Prop
  valid : ∀ i r b, matchesAt i r b → (own i).Nonempty ∧ late i ⊆ own i
  cover : ∀ r b, Event.regular k b r →
    ∃ A : Finset ι, (∀ i ∈ A, matchesAt i r b) ∧ 1 ≤ ∑ i ∈ A, weight i

namespace Design
variable (d : Design ι k n B)

def shape (i : ι) := snapshot k B (d.own i) (d.late i)

def item (p : ι × Shape n) :=
  snapOffer k B (d.own p.1) (d.late p.1) (d.matchesAt p.1) (d.weight p.1) p.2

def actual (p : ι × Shape n) :=
  ∃ r b, d.matchesAt p.1 r b ∧ d.shape p.1 r b = p.2

def catalog (stop : B ≤ 32) : Catalog (ι × Shape n) k n B where
  own p := d.own p.1
  late p := d.late p.1
  item := d.item
  actual := d.actual
  valid := by
    rintro ⟨i,e⟩ ⟨r,b,h,eq⟩
    change d.shape i r b = e at eq
    subst e
    obtain ⟨a,t⟩ := d.valid i r b h
    exact ⟨a,t,snapValid (k:=k) (r:=r) (b:=b) (d.matchesAt i) (d.weight i) t stop⟩
  cover := by
    rintro ⟨b,r⟩ reg
    obtain ⟨A,h,m⟩ := d.cover r b reg
    let f := fun i => (i,d.shape i r b)
    have inj : Function.Injective f := fun _ _ e => congrArg Prod.fst e
    let _ : DecidableEq (ι × Shape n) := Classical.typeDecidableEq _
    refine ⟨A.image f,?_,?_⟩
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact ⟨⟨r,b,h i hi,rfl⟩,snapFits (k:=k) (B:=B) (s:=d.own i) (L:=d.late i)
        (d.matchesAt i) (d.weight i) (h i hi)⟩
    rw [sum_image inj.injOn]
    exact m

#print axioms catalog
end Design
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

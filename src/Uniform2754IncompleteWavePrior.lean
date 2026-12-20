import Uniform2754IncompleteWaveSiteSlot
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
variable {k : Fin 3} {w : Path} {b : Bucket n} {B i : ℕ} {C X : Finset (Fin n)}

def earlier (p : Tapes (Fin n)) (w : Path) (B : ℕ) (L : List ℕ) (X : Finset (Fin n)) :=
  ∀ a ∈ X, ∃ j ∈ L, added p w B (j+1) a

def activeSet (k : Fin 3) (w : Path) (b : Bucket n) (B : ℕ) (C : Finset (Fin n)) :=
  ∀ a ∈ C, ∃ s, B ≤ s ∧ s < B+4 ∧ Reentry.event (Event.path k (b a)) w s ≠ .silent

theorem priorOwners (live : activeSet k w b B C) (L : List ℕ) (lt : ∀ j ∈ L, j < i)
    (ok : earlier (Event.tapes k b) w B L X) :
    (Cᶜ \ X)ᶜ.card ≤ C.card + X.card ∧
      ∀ a ∉ Cᶜ \ X, claimed (Event.path k (b a)) w B (B+i) := by
  have sub : (Cᶜ \ X)ᶜ ⊆ C ∪ X := by
    intro a m
    simp only [mem_compl,mem_sdiff,mem_union] at *
    tauto
  refine ⟨(card_le_card sub).trans (card_union_le _ _),?_⟩
  intro a out
  rcases mem_union.mp (sub (mem_compl.mpr out)) with m | m
  · exact Or.inl (live a m)
  obtain ⟨j,mj,r,l,x,hit,edge⟩ := ok a m
  have low := lt j mj
  rw [←Nat.add_assoc,Nat.add_sub_cancel] at hit
  exact Or.inr ⟨B+j,by omega,by omega,r,l,x,hit,edge.imp_right And.left⟩

#print axioms priorOwners
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

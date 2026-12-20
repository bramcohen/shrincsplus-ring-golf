import Uniform2754IncompleteWaveSiteTest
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
variable {w : Path} {B i b : ℕ} {A : Finset (Fin n)}

def added (p : Tapes (Fin n)) (w : Path) (B i : ℕ) (a : Fin n) :=
  ∃ r ≤ 8, ∃ x, (Partial.frame w (B+i-1)).marker p (B+i) r x a ∧ (x < size r ∨ r = 0 ∧ i < 4)

def centerAt (p : Tapes (Fin n)) (w : Path) (B i : ℕ) (inner : Bool) (a : Fin n) :=
  ∃ r ≤ inner.toNat, siteAt p w B i inner r inner.toNat a

theorem centerAdded {a : Fin n} {inner : Bool} (c : centerAt p w B i inner a)
    (early : inner = true → i < 4) :
    added p w B i a := by
  obtain ⟨r,l,u⟩ := c
  have b : inner.toNat ≤ 1 := by cases inner <;> decide
  refine ⟨r,by omega,_,u.2.1,?_⟩
  rcases presentEdge (depthTime inner (B+i)) u with lt | eq
  · exact Or.inl lt
  subst r
  cases inner
  · exact Or.inl (by decide)
  exact Or.inr ⟨rfl,early rfl⟩

structure WindowOK (p : Tapes (Fin n)) (w : Path) (B i b : ℕ) (inner : Bool)
    (A : Finset (Fin n)) : Prop where
  small : n ≤ 28
  lo : 29 ≤ B+i
  up : B+i ≤ 36
  joined : Joined p (46-(B+i)) (B+i) (Partial.frame w (B+i-1)).site
  miss : ¬Visited p (B+i) (Partial.frame w (B+i-1)).site
  early : inner = true → B+i ≤ 35
  hi : inner = true → i < 4
  used : Aᶜ.card ≤ b
  limit : ∀ a ∉ A, let h := depthAt inner (B+i)
    widthAt h (levelOf (Partial.frame w (B+i-1)) p (B+i) inner h a) ≤ stretch h * 2^i

theorem WindowOK.stock {inner : Bool} (H : WindowOK p w B i b inner A)
    (absent : ¬ ∃ a ∈ A, centerAt p w B i inner a)
    (k : Finset (Fin n) → ℚ≥0)
    (next : ∀ X ⊆ A, (∀ a ∈ X, added p w B i a) → 1 ≤ k X) :
    Stocked capacity28 inner i (B+i) 28 b (siteTest p w B) A k := by
  have no (a) (m : a ∈ A) := fun (r : ℕ) (l : r ≤ inner.toNat)
    (u : siteAt p w B i inner r inner.toNat a) => absent ⟨a,m,r,l,u⟩
  apply physicalStock H.small H.lo H.up H.joined H.miss inner i b H.early H.hi A H.used
    _ _ H.limit no
  · intro z d l u X sub
    refine ⟨rfl,?_⟩
    intro a ha
    exact retained (depthTime inner (B+i)) (u.trans (lastLe ..)) l (mem_filter.mp (sub ha)).2
  intro X sub bound
  apply next X sub
  intro a ha
  have low := (levelCases (f:=Partial.frame w (B+i-1)) (p:=p) (t:=B+i)
    (depthTime inner (B+i)) a).resolve_left (by rintro ⟨r,l,m⟩; exact no a (sub ha) r l m)
  have le := (bound a ha).trans (lastLe ..)
  obtain ⟨r,rl,x,v,_,edge⟩ := retained (f:=Partial.frame w (B+i-1)) (p:=p) (t:=B+i)
    (a:=a) (depthTime inner (B+i)) le low rfl
  exact ⟨r,rl.trans le,x,v.2.1,Or.inl edge⟩

#print axioms WindowOK.stock
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

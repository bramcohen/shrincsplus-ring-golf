import Uniform2754ChainRepairGapLift
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open Paired Paired.Forest
variable {A S : Finset (Core k)} {j b : ℕ} {M : ℚ} {g : Status}

def atTime (t : ℕ) : Status → ℕ
  | .pending => 0
  | .centered => t
  | .released a i .. => 4*a+i+1

def credit : Status → ℕ
  | .released _ _ rad mark => prepaid rad mark
  | _ => 1

structure Slice (k : Fin 3) (A : Finset (Core k)) (w : Path) (j : ℕ)
    (M : ℚ) (g : Status) : Prop where
  closed : Closed (routeOf k) A (atTime (j+1) g)
  size : (A.card : ℚ)*credit g  ≤  M
  live : g=.centered → ∀ y∈A,(routeOf k y).site (j+1)=w.site (j+1)
  virgin : g=.pending → ∀ y,y∈A ↔ (routeOf k y).site 0≠w.site 0
  freed : ∀ a i rad mark,g=.released a i rad mark →
    i<4 ∧ 4*a+i ≤ j ∧ Available rad i mark ∧
    (∀ y∈A, Released (routeOf k y) w (4*a+i+1) rad) ∧
    ∀ y∈A,∀ z∈A,(routeOf k y).site (4*a+i+1)=(routeOf k z).site (4*a+i+1)

theorem darkSlice (p : Package (routeOf k) Prod.fst w S A b M g)
    (hw : (w.site 0).val < Event.width k) (past : 4*b ≤ j) (dark : g.live=false) :
    Slice k A w j M g := by
  obtain ⟨_,_,c,l,_,h⟩ := p.carry
  have bound := Paired.totalHistory (widthOK k) hw h
  refine ⟨?_,?_,?_,?_,?_⟩
  · cases g <;> first | exact p.stable | contradiction
  · cases g with
    | released a i rad mark =>
      exact (le_div_iff₀ (prepaidPos h.2.2.2.2.1)).mp (sparseCount h.2.1)
    | _ => simpa [credit] using bound
  · intro q;subst g;contradiction
  · intro q y
    subst g
    exact ⟨fun t => (h.2.2 y t).1,p.untouched rfl y⟩
  intro a i rad mark e
  subst g
  obtain ⟨_,u,v,s,t,f⟩ := h.2
  exact ⟨v,by omega,s,t,f⟩

theorem openedOffset {t rad : ℕ} (h : Released a w t rad) (j : ℕ) :
    ∃ d : ℤ,d≠0 ∧ -(rad:ℤ) ≤ d ∧ d ≤ rad ∧ (releaseFrame w j t).atSite 0 (a.site t) d := by
  obtain ⟨d,e,ne,l,u⟩ := h
  cases h : w.dir j
  · refine ⟨-d,by omega,by omega,by omega,?_⟩
    simp [FrameOf.atSite,releaseFrame,orient,size,h,Geometry.same] at e ⊢
    omega
  refine ⟨d,ne,l,u,?_⟩
  simp [FrameOf.atSite,releaseFrame,orient,size,h,Geometry.same] at e ⊢
  omega

#print axioms darkSlice
#print axioms openedOffset
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


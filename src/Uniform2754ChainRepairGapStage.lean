import Uniform2754ChainRepairGapPackage
import Uniform2754ChainRepairGapIncoming
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open Paired.Forest
variable {d t : ℕ} {A : Finset (Core k)}
def onCore (k : Fin 3) (A : Finset (Core k)) (x : Ticket) := (draw k x).1∈A

theorem openBySite {a y : Path} (g : ∀ i,i≤d → a.site i=y.site i) :
    Paired.Forest.Prefix d a y := by
  refine ⟨g,fun i u => ?_⟩
  have h := g (i+1) u
  rw [Path.follows,Path.follows,g i u.le] at h
  exact stepChoice h

theorem visibleCore (h : Closed (routeOf k) A d) (l : d≤t) (u : t≤44) :
    Exposed k t (onCore k A) := by
  intro a ha n x b hx
  refine h _ hx _ (openBySite ?_)
  intro i e
  rw [drawSite _ _ _ (by omega),drawSite _ _ _ (by omega),Wide.start _ _ _ _ (by omega) (by omega)]

theorem stableCore (h : Closed (routeOf k) A d) (l : d≤t) :
    stableUntil k d t (onCore k A) := by
  intro x b hx
  refine h _ hx _ (openBySite ?_)
  intro i e
  rw [Window.rewriteBits,Equiv.apply_symm_apply,Window.patchStart _ _ _ _ _ (by omega)]

theorem looseCore (A : Finset (Core k)) (d : ℕ) : loose d (onCore k A) := by
  intro x y e _ hx
  refine show (draw k y).1 ∈ A from ?_
  have eq : (draw k y).1=(draw k x).1 := by
    apply (canonical k).2
    · exact congrArg (fun v => (draw k (v,x.2)).1.1) e.symm
    intro i hi
    rw [sameDir _ _ _ hi,sameDir _ _ _ hi]
    exact congrArg (fun v => Event.turn (v,x.2) i) e.symm
  exact eq.symm ▸ (show (draw k x).1 ∈ A from hx)

theorem countCore (A : Finset (Core k)) :
    probability (onCore k A) = (A.card : ℚ)/Fintype.card (Core k) := by
  let : Nonempty (Paths.Vector11 × PhysicalRanks.Column × Event.Other k) :=
    ⟨(draw k (Classical.arbitrary Ticket)).2⟩
  unfold probability onCore
  rw [avgCongr (draw k),avgProd]
  simp only [Equiv.apply_symm_apply,avgConst]
  simp only [avg,Masks.ind]
  congr 1
  have f (a : Core k) : (if a ∈ A then 1 else 0 : ℚ) = Masks.ind (a ∈ A) := by unfold Masks.ind;split_ifs <;> first | rfl | contradiction
  have q := Finset.sum_filter (s:=univ) (p:=fun a : Core k => a∈A) (f:=fun _ => (1:ℚ))
  simp only [show univ.filter (fun a => a ∈ A)=A by ext;simp,sum_const,nsmul_eq_mul,mul_one,f] at q
  exact q.symm
end Forest
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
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

end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

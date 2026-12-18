import Uniform2754ChainRepairGapPackage
import Uniform2754ChainRepairGapIncoming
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
#print axioms visibleCore
#print axioms stableCore
#print axioms looseCore
#print axioms countCore
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


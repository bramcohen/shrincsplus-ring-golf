import Uniform2754ChainOrderedProofTwin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial
variable {a w : Path} {p : Fin 44} {g t r : ℕ}

theorem sendGap (ne : a.site t ≠ w.site t)
    (e : nextSite a t = Sibling w t) :
    ∃ d : ℤ, -2 ≤ d ∧ d ≤ 2 ∧ d ≠ 0 ∧
      Geometry.same d (((a.site (t+1)).val:ℤ)-(w.site (t+1)).val) := by
  unfold nextSite Sibling at e
  obtain ⟨_,q⟩ := requiredSource ne e
  rw [a.follows,w.follows]
  have z := eqChild _ _ _ _ e
  cases y : a.dir t <;> cases v : w.dir t <;> simp [y,v] at q
  · refine ⟨-2,by decide,by decide,by decide,?_⟩
    simp [y,v,child] at z
    simp [Alias29.step,Geometry.same]
    omega
  · refine ⟨2,by decide,by decide,by decide,?_⟩
    simp [y,v,child] at z
    simp [Alias29.step,Geometry.same]
    omega

theorem sendOnce (ne : a.site t ≠ w.site t)
    (e : nextSite a t = Sibling w t) (lo : t < r) (hi : r ≤ t+4) :
    nextSite a r ≠ Sibling w r := by
  obtain ⟨d,dl,dh,dn,dg⟩ := sendGap ne e
  have q := physicalGap (unitTape a) w (t+1) (r-(t+1)) () dg
  rw [Nat.add_sub_of_le lo] at q
  obtain ⟨no0,no1⟩ := noInsideWord q dl dh (by omega) dn
  intro u
  have neq : a.site r ≠ w.site r := by
    intro eq
    apply no0
    change Geometry.same 0 (((a.site r).val:ℤ)-(w.site r).val)
    rw [eq,sub_self];rfl
  have h := aliasNeeded neq u
  apply no1
  change Geometry.alt (-1) 2 (((a.site r).val:ℤ)-(w.site r).val)
  rcases h with m|m
  · exact ⟨0,by decide,by decide,by unfold Geometry.same at *;omega⟩
  exact ⟨1,by decide,by decide,by unfold Geometry.same at *;omega⟩

theorem notCenterAtSwitch (u : g ≤ 8)
    (start : (firstFrame k x p.val).atSite g (a.site (p.val+1+g)) (1024+size g)) :
    a.site (p.val+1+g) ≠ (Event.path k x).site (p.val+1+g) := by
  obtain ⟨y,lo,hi,e⟩ := positionCone (Event.path k x) p.val g
  intro eq
  rw [eq] at start
  have q := size_mono u
  change size g ≤ 256 at q
  exact different (by omega) (by omega) (e.symm.trans start)
#print axioms sendOnce
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

variable {p : Fin 44} {g t : ℕ}
def afterPair (k : Fin 3) (x : Ticket) (p : Fin 44) (g : ℕ) (z : Ticket × Ticket) (old : Bool) :=
  let q := twins (p.val+1+g) ((firstFrame k x p.val).turnBit false) z
  if old then mask k x p g q.2 else carry k x p g q.1

def outwardBit (k : Fin 3) (x : Ticket) (p : Fin 44) (g : ℕ) (a : Ticket) : Bool :=
  decide (Event.turn a (p.val+1+g)=(firstFrame k x p.val).turnBit false)

theorem selectedBranch (z : Ticket × Ticket) :
    afterPair k x p g z (outwardBit k x p g z.1) = branch k x p g z := by
  simp [afterPair,branch,outwardBit]

theorem pairStart (z : Ticket × Ticket) (pre : p.val+1+g < 44) :
    nextSite (afterPair k x p g z false) (p.val+1+g) =
    nextSite (carry k x p g z.1) (p.val+1+g) := by
  have eq : Event.turn (twins (p.val+1+g) ((firstFrame k x p.val).turnBit false) z).1 (p.val+1+g)
       = Event.turn z.1 (p.val+1+g) := by
    unfold twins
    split
    · exact (graftDir _ _ _ (by omega : p.val+1+g<46)).trans (if_neg (by omega))
    rfl
  have same (a : Ticket) : (firstFrame k x p.val).atSite g
      ((carry k x p g a).site (p.val+1+g)) (size g - Bool.toNat false) :=
    walking (j:=p.val) (k:=k) (x:=x) (Event.path k a) false
      (!((firstFrame k x p.val).turnBit (Event.turn a (p.val+1+g)))) (le_refl g)
  simp only [nextSite,afterPair,Bool.false_eq_true,if_false,carryDir _ _ _ _ _ (le_refl (p.val+1+g)),
    if_true,eq]
  exact congrArg (fun s => move s _) (samePoint (same _) (same _))

theorem pairSend (z : Ticket × Ticket) (u : g ≤ 8) (pre : p.val+1+g < 44)
    (start : (firstFrame k x p.val).atSite g ((Event.path k z.1).site (p.val+1+g)) (1024+size g))
    (after : p.val < t) (endp : t < 46)
    (hit : inside (firstFrame k x p.val) (t-p.val) (nextSite (Event.path k z.1) t)) :
    p.val+1+g ≤ t ∧ nextSite (Event.path k z.1) t =
      nextSite (afterPair k x p g z (if t=p.val+1+g then false else outwardBit k x p g z.1)) t := by
  rcases lt_trichotomy t (p.val+1+g) with e|e|e
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show p.val+1 ≤ t by omega)
    rw [show p.val+1+i-p.val=i+1 by omega] at hit
    obtain ⟨y,l,h,s⟩ := hit
    have q : (firstFrame k x p.val).atSite g ((Event.path k z.1).site (p.val+1+g))
          (↑(1024+2^g : ℕ)) := by push_cast;exact start
    exact (earlier q (by omega : i<g) u s l h).elim
  · subst t
    rw [if_pos rfl,pairStart z pre]
    rw [show p.val+1+g-p.val=g+1 by omega] at hit
    exact ⟨le_rfl,(commonSend z u start hit).2⟩
  refine ⟨e.le,?_⟩
  rw [if_neg (by omega),selectedBranch,nextSite,nextSite,linked z start e endp.le,linkedBit z e endp]
  rfl
#print axioms pairSend
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

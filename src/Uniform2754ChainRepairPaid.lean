import Uniform2754ChainRepairJoint
import Uniform2754ChainRepairChart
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
section
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

private theorem chainReach {x y z : ℤ} {m n : ℕ}
    (a : Geometry.reaches x m y) (b : Geometry.reaches y n z) : Geometry.reaches x (m+n) z := by
  induction n generalizing z with
  | zero =>
    obtain ⟨v,l,u,e⟩ := a
    exact ⟨v,l,u,Eq.trans e (zeroReach b)⟩
  | succ n ih =>
    obtain ⟨v,d,t,c,e⟩ := oneStep.mp b
    exact oneStep.mpr ⟨v,d,ih t,c,e⟩

theorem directVisible (l : B ≤ s) (h : s+4≤36)
    (e : ¬Models a w s .dark) : visible B w a := by
  by_contra bad
  apply e
  refine ⟨trivial,?_⟩
  intro i hi
  have neq : a.site (s+i) ≠ w.site (s+i) :=
    fun p => bad (together (by omega) (by omega) p)
  have diff (b c) : step (a.site (s+i)) b ≠ step (w.site (s+i)) c :=
    fun p => bad (localHit (by omega) (by omega) (aliasNeeded neq p))
  simp [slot,Reentry.event,emit,neq,diff,Run.atSlot]

theorem stampVisible (l : B ≤ s) (h : s+4≤36)
    {t : Wide.Ticket} (e : t.keeps s a w) : visible B w a := by
  obtain ⟨x,hx,b,u⟩ := inGroup.hit e
  let i := s+t.d.val
  let j := t.j
  let f := frame w i
  let c := if f.reverse then size j-1-x else x
  let y := size j * (f.site.val : ℤ) + c
  let z : Site := ⟨(y%2049).toNat,by omega⟩
  change x ≤ size j/2 at b
  have hv := size_pos j
  have hj : j≤8 := t.small
  have e₁ : Geometry.reaches (w.site B).val (i+1-B) f.site.val :=
    next (w:=w) (s:=w.site i) (b:= !(w.dir i)) (by unfold i;omega)
      (by simpa only [Nat.add_sub_of_le (show B ≤ i by unfold i;omega)] using
        tapeReach w.site w.dir w.follows B (i-B))
  have e₂ : Geometry.reaches f.site.val j z.val := by
    refine ⟨c,?_,?_,?_⟩
    · unfold c;split <;> omega
    · unfold c;split <;> omega
    change Geometry.same y ((y%2049).toNat:ℤ)
    unfold Geometry.same;omega
  refine Or.inr ⟨i+1+j,by unfold i;omega,by unfold i;omega,z,?_,?_⟩
  · rw [show i+1+j-B=i+1-B+j by unfold i;omega]
    exact chainReach e₁ e₂
  change f.atSite j (a.site (i+1+j)) (1024+x) at u
  cases r : f.reverse
  · left
    simp only [z,y,c,FrameOf.atSite,Geometry.orient,r,Bool.false_eq_true,if_false,Geometry.same] at u ⊢
    omega
  · right
    simp only [z,y,c,FrameOf.atSite,Geometry.orient,r,if_true,Geometry.same] at u ⊢
    omega

theorem continueVisible (l : B≤36) {b : Bucket n} {T : Finset (Fin n)}
    (cont : essential 36 k x b T) (i : Fin n) (hi : i∈T) :
    visible B (Event.path k x) (Event.path k (b i)) := by
  obtain ⟨q,h,p,_⟩ := cont.2 i hi
  cases q with
  | early | cover => exact False.elim h
  | last j => exact byProbe (by omega) (q:=.last j) trivial p
  | later j ys =>
    exact byProbe (by omega) (q:=.later j ys) (l.trans p.1) ⟨l.trans p.1,p.2⟩
#print axioms directVisible
#print axioms stampVisible
#print axioms continueVisible
end

variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

variable {q z : ℕ} {b : Bucket n}
abbrev OrderedOffers (n : ℕ) := Wide.Repair.Offer (Fin n) × Wide.Repair.Offer (Fin n)

def paidHere (k : Fin 3) (x : Ticket) (b : Bucket n) (s : ℕ) (ys : Wide.Repair.Offer (Fin n)) :=
  Wide.Repair.direct k b x s ∪ (ys.flatten.map Prod.fst).toFinset
private theorem supportVisible {H : Type} [Fintype H] [DecidableEq H]
    (a : H → Contacts.Path) (w : Contacts.Path)
    (l : B ≤ s) (h : s+4≤36) (ys : Wide.Repair.Offer H)
    (v : ∀ xs ∈ ys, Wide.Repair.occurs s a w xs) (i : H)
    (m : i ∈ Wide.busy a w s ∪ (ys.flatten.map Prod.fst).toFinset) :
    visible B w (a i) := by
  rcases mem_union.mp m with u|u
  · exact directVisible l h (mem_filter.mp u).2
  obtain ⟨⟨j,t⟩,ht,e⟩ := List.mem_map.mp (List.mem_toFinset.mp u)
  change j=i at e
  subst j
  obtain ⟨xs,xm,tm⟩ := List.mem_flatten.mp ht
  exact stampVisible l h (t:=t) (v xs xm (i,t) tm)

theorem paidVisible (l : B ≤ s) (h : s+4≤36) {ys : Wide.Repair.Offer (Fin n)}
    (v : Wide.Repair.fits q z k b x s ys) {i : Fin n} (m : i ∈ paidHere k x b s ys) :
    visible B (Event.path k x) (Event.path k (b i)) :=
  supportVisible (Event.path k ∘ b) (Event.path k x) l h ys v.2 i m

def used (B : ℕ) (k : Fin 3) (x : Ticket) (b : Bucket n) (T : Finset (Fin n)) (ys : OrderedOffers n) :=
  T ∪ paidHere k x b 32 ys.2 ∪ (if B=28 then paidHere k x b 28 ys.1 else ∅)
def viable (q z B : ℕ) (k : Fin 3) (x : Ticket) (b : Bucket n) (ys : OrderedOffers n) :=
  Wide.Repair.fits q z k b x 32 ys.2 ∧
    if B=28 then Wide.Repair.fits q z k b x 28 ys.1 else ys.1=[]
def shares (q z B : ℕ) (k : Fin 3) (x : Ticket) (b : Bucket n) (ys : OrderedOffers n) :=
  (if B=28 then Wide.Repair.charge q z k b x 28 ys.1 else 1) * Wide.Repair.charge q z k b x 32 ys.2

theorem viablePays (h : Event.regular k b x) (hq : n ≤ q) (v : Wave.valid q z) :
    Wide.Repair.Pays (viable q z B k x b) (shares q z B k x b) := by
  have nn : Fintype.card (Fin n) ≤ q := by simpa
  by_cases eq : B=28
  · obtain ⟨L,lv,p⟩ := Wide.Repair.joint h nn v
    refine ⟨L,?_,?_⟩
    · intro i hi
      obtain ⟨⟨a,b⟩,c⟩ := lv i hi
      exact ⟨⟨b,by rw [if_pos eq];exact a⟩,by rw [shares,if_pos eq];exact c⟩
    simpa only [shares,if_pos eq] using p
  obtain ⟨L,lv,p⟩ := Wide.Repair.regular h nn v 32 (by decide)
  let f : Wide.Repair.Offer (Fin n) → OrderedOffers n := fun i => ([],i)
  have inj : Function.Injective f := fun _ _ e => congrArg Prod.snd e
  refine ⟨L.image f,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact ⟨⟨(lv j hj).1,by simp [eq,f]⟩,by simpa [shares,f,eq] using (lv j hj).2⟩
  rw [sum_image inj.injOn]
  simpa [shares,f,eq] using p

namespace Plan
variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)
theorem extractPaid (l : B=28 ∨ B=32) (p : d.permit s x b) (hq : n ≤ q)
    (v : Wave.valid q z) :
    ∃ (a : ↥s ↪ Fin n) (T : Finset (Fin n)), essential 36 k x b T ∧
      Wide.Repair.Pays (fun ys => viable q z B k x b ys ∧ ∃ u, d.paid B x b (used B k x b T ys) u a)
        (shares q z B k x b) := by
  obtain ⟨h,a,ha⟩ := d.serveFull p
  obtain ⟨T,t,e⟩ := minimal (B:=36) h
  obtain ⟨L,lv,sm⟩ := viablePays (B:=B) h hq v
  refine ⟨a,T,e,L,?_,sm⟩
  intro ys hy
  obtain ⟨u,c⟩ := lv ys hy
  have val (j) (hj : j ∈ used B k x b T ys) :
      visible B (Event.path k x) (Event.path k (b j)) := by
    rcases mem_union.mp hj with h₁|h₁
    · rcases mem_union.mp h₁ with z|z
      · exact continueVisible (by omega) e j z
      exact paidVisible (by omega) (by decide) u.1 z
    have r := u.2
    split at h₁
    · rename_i eq
      rw [if_pos eq] at r
      exact paidVisible eq.le (by decide) r h₁
    simp at h₁
  have aux (j : Fin n) : ∃ w,j ∈ used B k x b T ys →
      allowed B w ∧ visit k B ⟨(Event.path k x).site B,false⟩ w (b j) := by
    by_cases hj : j ∈ used B k x b T ys
    · obtain ⟨w,h⟩ := read (by omega) (val j hj)
      exact ⟨w,fun _ => h⟩
    exact ⟨⟨0,0,[]⟩,fun e => (hj e).elim⟩
  choose w hw using aux
  exact ⟨⟨u,w,t.mono (subset_union_left.trans subset_union_left),h,hw,ha⟩,c⟩
#print axioms extractPaid
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

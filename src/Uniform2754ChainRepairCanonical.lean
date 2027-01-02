import Uniform2754ChainRepairTerminal
import Uniform2754ChainRepairAnchor
import Uniform2754ChainRepairSupport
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

namespace Timing
variable {q z u : ℕ} {b : Bucket n} {i : Fin n}

def onTime (k : Fin 3) (x : Ticket) (b : Bucket n) (s : ℕ)
    (ys : Wide.Repair.Offer (Fin n)) (i : Fin n) (u : ℕ) :=
  if i ∈ Wide.Repair.direct k b x s then startsAt (Event.path k (b i)) (Event.path k x) s u
  else ∃ t : Wide.Ticket, (i,t) ∈ ys.flatten ∧ u=s+t.d.val+1+t.j

theorem here (l : B ≤ s) (h : s+4≤36) {ys : Wide.Repair.Offer (Fin n)}
    (v : Wide.Repair.fits q z k b x s ys) (m : i ∈ paidHere k x b s ys)
    (front : (Event.path k (b i)).site s = (Event.path k x).site s → s=B) :
    ∃ u, onTime k x b s ys i u ∧ exposedAt B (Event.path k x) (Event.path k (b i)) u := by
  by_cases c : i ∈ Wide.Repair.direct k b x s
  · obtain ⟨u,j,a⟩ := directAt (a:=Event.path k (b i)) (w:=Event.path k x)
      l h (mem_filter.mp c).2 front
    exact ⟨u,by rw [onTime,if_pos c];exact j,a⟩
  obtain ⟨⟨j,t⟩,ht,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ((mem_union.mp m).resolve_left c))
  change j=i at e
  subst j
  obtain ⟨xs,xm,tm⟩ := List.mem_flatten.mp ht
  refine ⟨_,?_,stampAt l h (t:=t) (v.2 xs xm (i,t) tm)⟩
  rw [onTime,if_neg c]
  exact ⟨t,ht,rfl⟩

def whenPaid (k : Fin 3) (B : ℕ) (x : Ticket) (b : Bucket n)
    (ys : OrderedOffers n) (i : Fin n) (u : ℕ) :=
  if B=28 ∧ i∈paidHere k x b 28 ys.1 then onTime k x b 28 ys.1 i u
  else if i∈paidHere k x b 32 ys.2 then onTime k x b 32 ys.2 i u
  else 36 ≤ u ∧ exposedAt 36 (Event.path k x) (Event.path k (b i)) u

private theorem reachCombine {x y z : ℤ} {m n : ℕ}
    (a : Geometry.reaches x m y) (b : Geometry.reaches y n z) : Geometry.reaches x (m+n) z := by
  induction n generalizing z with
  | zero =>
    obtain ⟨v,l,u,e⟩ := a
    exact ⟨v,l,u,Eq.trans e (zeroReach b)⟩
  | succ n ih =>
    obtain ⟨v,d,t,c,e⟩ := oneStep.mp b
    exact oneStep.mpr ⟨v,d,ih t,c,e⟩

private theorem extend {t : ℕ} (l : B ≤ t) (h : exposedAt t w a u)
    (notCenter : a.site t≠w.site t) : exposedAt B w a u := by
  obtain ⟨g,p,r⟩ := h
  obtain ⟨s,m,e⟩ := r.resolve_left (fun d => notCenter d.2)
  have init : Geometry.reaches (w.site B).val (t-B) (w.site t).val := by
    simpa only [Nat.add_sub_of_le l] using tapeReach w.site w.dir w.follows B (t-B)
  refine ⟨l.trans g,p,Or.inr ⟨s,?_,e⟩⟩
  rw [show u-B=t-B+(u-t) by omega]
  exact reachCombine init m

theorem position (l : B=28 ∨ B=32) {ys : OrderedOffers n} {T : Finset (Fin n)}
    (cont : Plan.pinned36 k x b T) (v : viable q z B k x b ys) (m : i∈used B k x b T ys) :
    ∃ u, whenPaid k B x b ys i u ∧ exposedAt B (Event.path k x) (Event.path k (b i)) u := by
  by_cases d : B=28 ∧ i∈paidHere k x b 28 ys.1
  · have c := v.2
    rw [if_pos d.1] at c
    obtain ⟨u,a,g⟩ := here d.1.le (by decide) c d.2 (fun _ => d.1.symm)
    exact ⟨u,by rw [whenPaid,if_pos d];exact a,g⟩
  by_cases e : i∈paidHere k x b 32 ys.2
  · have f (c : (Event.path k (b i)).site 32=(Event.path k x).site 32) : 32=B := by
      rcases l with l|l
      · have u : i ∈ Wide.Repair.survivors k b x 28 := mem_filter.mpr ⟨mem_univ _,c⟩
        exact (d ⟨l,mem_union_left _ (Wide.Repair.outgoing u)⟩).elim
      exact l.symm
    obtain ⟨u,a,g⟩ := here (by omega : B ≤ 32) (by decide) v.1 e f
    exact ⟨u,by rw [whenPaid,if_neg d,if_pos e];exact a,g⟩
  have mem : i∈T := by
    rcases mem_union.mp m with r|r
    · exact (mem_union.mp r).resolve_right e
    split at r
    · exact (d ⟨by assumption,r⟩).elim
    simp at r
  have ne : (Event.path k (b i)).site 36≠(Event.path k x).site 36 := by
    intro c
    have u : i ∈ Wide.Repair.survivors k b x 32 := mem_filter.mpr ⟨mem_univ _,c⟩
    exact e (mem_union_left _ (Wide.Repair.outgoing u))
  obtain ⟨u,g,h,z,r,a⟩ := (Plan.captured (B:=36) cont le_rfl i mem).resolve_left ne
  have f : exposedAt 36 (Event.path k x) (Event.path k (b i)) u :=
    ⟨g,h,Or.inr ⟨z,r,a⟩⟩
  exact ⟨u,by rw [whenPaid,if_neg d,if_neg e];exact ⟨g,f⟩,extend (by omega) f ne⟩

#print axioms position
end Timing
end

section
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Plan
variable {q z j : ℕ} {b : Bucket n} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)

theorem extractAnchored (l : B=28 ∨ B=32) (p : d.permit s x b) (hq : n ≤ q)
    (v : Wave.valid q z) :
    ∃ (a : ↥s ↪ Fin n) (T : Finset (Fin n)), pinned36 k x b T ∧
      Wide.Repair.Pays (fun ys => viable q z B k x b ys ∧ ∃ u, d.paid B x b (used B k x b T ys) u a)
        (shares q z B k x b) := by
  obtain ⟨h,a,ha⟩ := d.serveFull p
  obtain ⟨T,t,e⟩ := anchor h
  obtain ⟨L,lv,sm⟩ := viablePays (B:=B) h hq v
  refine ⟨a,T,e,L,?_,sm⟩
  intro ys hy
  obtain ⟨u,c⟩ := lv ys hy
  have val (j) (hj : j ∈ used B k x b T ys) :
      visible B (Event.path k x) (Event.path k (b j)) := by
    rcases mem_union.mp hj with h₁|h₁
    · rcases mem_union.mp h₁ with z|z
      · exact captured e (by omega) j z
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
#print axioms extractAnchored
end Plan
end

variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Timing
variable {q z : ℕ} {b : Bucket n} {i : Fin n} {ys : OrderedOffers n}

def accepts (k : Fin 3) (B : ℕ) (x : Ticket) (b : Bucket n)
    (ys : OrderedOffers n) (i : Fin n) (v : Role) :=
  whenPaid k B x b ys i (B+v.lag) ∧ contact k B x (b i) v

def chosen (k : Fin 3) (B : ℕ) (x : Ticket) (b : Bucket n)
    (ys : OrderedOffers n) (i : Fin n) (v : Role) :=
  accepts k B x b ys i v ∧
    (∀ u,accepts k B x b ys i u → v.lag ≤ u.lag) ∧
    ∀ u,accepts k B x b ys i u → v.lag=u.lag → v.offset.natAbs ≤ u.offset.natAbs

theorem existsChosen (l : B=28 ∨ B=32) {T : Finset (Fin n)}
    (cont : Plan.pinned36 k x b T) (v : viable q z B k x b ys) (m : i∈used B k x b T ys) :
    ∃ w,chosen k B x b ys i w := by
  obtain ⟨a,p,e⟩ := position l cont v m
  obtain ⟨w,hw,c⟩ := readAt e
  have y : ∃ u : ℕ,∃ v, accepts k B x b ys i v ∧ v.lag=u :=
    ⟨_,w,⟨by rw [hw];exact p,c⟩,rfl⟩
  have t : ∃ o : ℕ,∃ v,accepts k B x b ys i v ∧ v.lag=Nat.find y ∧ v.offset.natAbs=o := by
    obtain ⟨w,e,z⟩ := Nat.find_spec y
    exact ⟨_,w,e,z,rfl⟩
  obtain ⟨u,e,hv,f⟩ := Nat.find_spec t
  refine ⟨u,e,?_,?_⟩
  · intro t m
    rw [hv]
    exact Nat.find_min' y ⟨t,m,rfl⟩
  intro r m eq
  rw [f]
  exact Nat.find_min' t ⟨r,m,eq.symm.trans hv,rfl⟩

theorem unique {v w : Role} (h : chosen k B x b ys i v)
    (m : chosen k B x b ys i w) : v=w := by
  have l := le_antisymm (h.2.1 w m.1) (m.2.1 v h.1)
  have q := le_antisymm (h.2.2 w m.1 l) (m.2.2 v h.1 l.symm)
  have vo : 0≤v.offset := by
    rcases h.1.2.1.2.2 with a|a <;> omega
  have wo : 0≤w.offset := by
    rcases m.1.2.1.2.2 with a|a <;> omega
  have c : v.offset=w.offset := by omega
  have eq : v.bits.length=w.bits.length := by
    have a := h.1.2.1.2.1
    have b := m.1.2.1.2.1
    omega
  have z := h.1.2.2.2
  rw [l] at z
  have u := turnUnique eq z m.1.2.2.2
  cases v; cases w; congr
#print axioms unique
end Timing

namespace Plan
variable {q z j : ℕ} {b : Bucket n} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)

theorem timedExtraction (l : B=28 ∨ B=32) (p : d.permit s x b) (hq : n ≤ q)
    (v : Wave.valid q z) :
    ∃ (a : ↥s ↪ Fin n) (T : Finset (Fin n)), pinned36 k x b T ∧
      Wide.Repair.Pays (fun ys => viable q z B k x b ys ∧
        ∃ u, d.paid B x b (used B k x b T ys) u a ∧
          ∀ i∈used B k x b T ys,Timing.chosen k B x b ys i (u i))
        (shares q z B k x b) := by
  obtain ⟨a,T,e,L,lv,sm⟩ := d.extractAnchored l p hq v
  refine ⟨a,T,e,L,?_,sm⟩
  intro ys hy
  obtain ⟨⟨m,v,t⟩,lo⟩ := lv ys hy
  have localRole (j : Fin n) : ∃ u,j ∈ used B k x b T ys → Timing.chosen k B x b ys j u := by
    by_cases hj : j ∈ used B k x b T ys
    · obtain ⟨w,h⟩ := Timing.existsChosen l e m hj
      exact ⟨w,fun _ => h⟩
    exact ⟨⟨0,0,[]⟩,fun e => (hj e).elim⟩
  choose u hu using localRole
  exact ⟨⟨m,u,⟨t.1,t.2.1,fun j hj => (hu j hj).1.2,t.2.2.2⟩,hu⟩,lo⟩
#print axioms timedExtraction
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

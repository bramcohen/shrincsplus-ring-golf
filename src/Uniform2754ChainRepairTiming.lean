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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


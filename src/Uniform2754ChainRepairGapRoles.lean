import Uniform2754ChainRepairGapPhysical
import Uniform2754ChainRepairGapGeometry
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


namespace GapEdges
variable {xs : Demand n}
def tag (xs : Demand n) (a : Fin n) : Tile ⊕ Fin n :=
  if a∈owners xs then Sum.inl (forget (heads xs a)) else Sum.inr a

theorem tagInj (d : (xs.map forget).Nodup) : Function.Injective (tag xs) := by
  intro a b e
  unfold tag at e
  split_ifs at e with m h g <;> simp at e
  · have p := headSpec a m
    have q := headSpec b h
    have r := List.inj_on_of_nodup_map d p.1 q.1 e
    exact p.2.1.symm.trans ((congrArg Mark.key r).trans q.2.1)
  exact e

def rekey {X : Type} [DecidableEq X] (l : List X) :=
  l.map (fun z => l.reverse.dedup.reverse.idxOf z)

theorem index {X Y : Type} [DecidableEq X] [DecidableEq Y] {f : X → Y}
    (h : Function.Injective f) (l : List X) (z : X) :
    (l.map f).idxOf (f z)=l.idxOf z := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases u : a=z
    · subst a;simp
    have m := mt (@h a z) u
    simp [List.idxOf_cons,u,m,Ne.symm u,Ne.symm m,ih]

theorem keyLinks (d : (xs.map forget).Nodup) :
    rekey ((xs.map Mark.key).map (tag xs))=links xs := by
  have h := tagInj d
  unfold rekey links
  rw [←List.map_reverse,List.dedup_map_of_injective h,←List.map_reverse,List.map_map]
  exact List.map_congr_left (fun a _ => index h _ a)
end GapEdges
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


namespace GapEdges
variable {xs : Demand n}
def home (xs : Demand n) (a : Fin n) := forget (heads xs a)
def late (xs : Demand n) (a : Fin n) :=
  if h : a∈repeatedSet xs then (show returns xs a from (mem_filter.mp h).2).choose
  else heads xs a
def here (xs : Demand n) (a : Fin n) := forget (late xs a)
def seen (xs : Demand n) := (repeatedSet xs).image (here xs)
def sideOf (t z : Tile) :=
  t.1<10 ∧ ((t.2=0 ∧ 512<z.2) ∨ (t.2=size t.1 ∧ z.2<512))
structure Regular (xs : Demand n) : Prop where
  nd : (xs.map forget).Nodup
  unique : ∀ z t u, t∈xs.map forget → u∈xs.map forget → sideOf t z → sideOf u z → t=u
  valid : ∃ f p t,GapReceipt.Listed f p t 11 xs

theorem lateSpec {a : Fin n} (h : a∈repeatedSet xs) :
    late xs a ∈ xs ∧ (late xs a).key=a ∧ (heads xs a).i<(late xs a).i := by
  unfold late
  rw [dif_pos h]
  exact (show returns xs a from (mem_filter.mp h).2).choose_spec

theorem Regular.inj (r : Regular xs) : Set.InjOn (here xs) (repeatedSet xs:Set (Fin n)) := by
  intro a ha b hb e
  have p := lateSpec ha
  have q := lateSpec hb
  have w := List.inj_on_of_nodup_map r.nd p.1 q.1 e
  exact p.2.1.symm.trans ((congrArg Mark.key w).trans q.2.1)

theorem Regular.subset (r : Regular xs) : seen xs ⊆ (xs.map forget).toFinset := by
  intro t m
  obtain ⟨a,g,rfl⟩ := mem_image.mp m
  exact List.mem_toFinset.mpr (List.mem_map_of_mem (lateSpec g).1)

theorem Regular.notSeen (r : Regular xs) {a} (m : a∈owners xs) : home xs a ∉ seen xs := by
  intro h
  obtain ⟨b,g,q⟩ := mem_image.mp h
  obtain ⟨u,hb,lt⟩ := lateSpec g
  obtain ⟨w,ha,_⟩ := headSpec a m
  have v := List.inj_on_of_nodup_map r.nd u w q
  have ab := hb.symm.trans ((congrArg Mark.key v).trans ha)
  subst b
  rw [v] at lt
  omega

theorem Regular.second (r : Regular xs) {z : Mark (Fin n)} (m : z∈xs)
    (d : z≠heads xs z.key) :
    forget z∈seen xs ∧ sideOf (home xs z.key) (forget z) := by
  obtain ⟨f,p,t,e⟩ := r.valid
  have own := owns m
  obtain ⟨u,w,k⟩ := (GapReceipt.atMostTwo e le_rfl z.key own z m rfl).resolve_left d
  have h : z.key∈repeatedSet xs := mem_filter.mpr ⟨own,u⟩
  obtain ⟨l,link,lt⟩ := lateSpec h
  obtain ⟨g,q,_⟩ := headSpec z.key own
  have y := (e _ g).2
  rw [q] at y
  have v := (e _ l).2
  rw [link] at v
  have ep := side y v lt (Nat.le_of_lt_succ (e _ l).1)
  have eq := ep.1.trans w.symm
  rw [eq] at v
  have xeq := sameTime v (e z m).2 (by omega)
  refine ⟨mem_image.mpr ⟨z.key,h,Prod.ext eq xeq⟩,?_⟩
  unfold sideOf home forget
  simp only
  have := ep.1
  rcases ep.2 with g|g
  · exact ⟨by omega,Or.inl ⟨g.1,by omega⟩⟩
  exact ⟨by omega,Or.inr ⟨g.1,by omega⟩⟩
end GapEdges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

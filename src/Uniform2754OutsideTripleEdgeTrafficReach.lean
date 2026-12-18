import Uniform2754OutsideTripleEdgeTrafficTrace
import Uniform2754OutsideTripleEdgeVisitWords
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
open Contacts Batch Finset Uniform2754.HighSource Paths Repair Interior
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000
variable {n : ℕ} {k : Fin 3} {r : Ticket} {D : Traffic n} {a : Bucket n}

theorem seePair {t : ℕ} {x : Ticket} {s : Site} {b : Bool}
    (z : (Event.path k x).site t = s) (f : (Event.path k x).dir t = b) :
    seen k (pair t s b) x := by
  intro p hp
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · exact (Path.follows ..).trans (congrArg₂ step z f)
  · exact z

def sending (k : Fin 3) (r x : Ticket) (A : Finset ℕ) :=
  A.filter fun t => (Event.path k x).site (t+1) ≠ Sibling (Event.path k r) t

theorem directSeen (h : D.along k r a) (i : Fin n) (t : ℕ) (m : t ∈ D.times i) :
    seen k (directSites (Event.path k r) (D.centers i) (sending k r (a i) (D.times i)) t) (a i) := by
  let v := Event.path k (a i)
  let w := Event.path k r
  have pos : t∈D.centers i ↔ v.site t=w.site t := by
    refine ⟨h.1.center i t,fun e => ?_⟩
    exact (h.1.visit i t m).resolve_left (fun p => p.1 e)
  have z : t∈sending k r (a i) (D.times i) ↔ v.site (t+1) ≠ Sibling w t := by simp [sending,m,v,w]
  by_cases visit : v.site (t+1)=Sibling w t
  · have p : step (v.site t) (v.dir t) = step (w.site t) (!(w.dir t)) :=
      (v.follows t).symm.trans visit
    dsimp only [directSites]
    rw [if_neg (mt z.mp (not_not.mpr visit))]
    rcases stepOrigin _ _ _ _ p with ⟨eq,d⟩|⟨eq,d⟩
    · simp only [if_pos (pos.mpr eq)]
      exact seePair eq d
    · have no : t ∉ D.centers i := by
        intro f
        rw [pos.mp f] at p
        have e := stepChoice p
        cases hv : w.dir t <;> simp [hv] at d e <;> simp_all
      simp only [if_neg no]
      exact seePair eq d
  have p : step (v.site t) (!(v.dir t)) = step (w.site t) (!(w.dir t)) :=
    ((h.2 i t m).resolve_left visit).1
  dsimp only [directSites]
  rw [if_pos (z.mpr visit)]
  rcases stepOrigin _ _ _ _ p with ⟨eq,d⟩|⟨eq,d⟩
  · simp only [if_pos (pos.mpr eq)]
    exact seePair eq (by simpa using congrArg Bool.not d)
  · have no : t ∉ D.centers i := by
      intro f
      rw [pos.mp f] at p
      have e := stepChoice p
      cases hv : w.dir t <;> simp [hv] at d e <;> simp_all
    simp only [if_neg no]
    exact seePair eq (by simpa using congrArg Bool.not d)

theorem startSeen (h : D.along k r a) (i : Fin n) (t : ℕ) (m : t ∈ D.starts i) :
    seen k (startSites (Event.path k r) t) (a i) := by
  obtain ⟨u,f⟩ := h.1.land i t m
  rw [Path.follows,Path.follows] at f
  obtain ⟨e,d⟩ := (stepOrigin _ _ _ _ f).resolve_left (fun g => u.1 g.1)
  exact seePair e d

def sheetTrace (k : Fin 3) (r : Ticket) (D : Traffic n) (i : Fin n) (U : Finset ℕ) :=
  listed (Event.path k r) (D.times i) (D.starts i) (D.centers i) U

def sheetTest (k : Fin 3) (r : Ticket) (D : Traffic n) (i : Fin n) (x : Ticket) :=
  ∃ U ∈ (D.times i).powerset, order k (sheetTrace k r D i U) (wins (draw k r).2.1 U) x

theorem sheetSeen (h : D.along k r a) (i : Fin n) : sheetTest k r D i (a i) := by
  refine ⟨sending k r (a i) (D.times i),mem_powerset.mpr (filter_subset _ _),?_,?_⟩
  · intro p hp
    rw [sheetTrace,listed,List.mem_mergeSort,raw,List.mem_append,List.mem_append] at hp
    rcases hp with (u|u)|u
    · obtain ⟨t,m,e⟩ := List.mem_flatMap.mp u
      exact directSeen h i t (mem_toList.mp m) _ e
    · obtain ⟨t,m,e⟩ := List.mem_flatMap.mp u
      exact startSeen h i t (mem_toList.mp m) _ e
    obtain ⟨t,m,rfl⟩ := List.mem_map.mp u
    exact h.1.center i t (mem_toList.mp m)
  intro t ht
  obtain ⟨m,q⟩ := mem_filter.mp ht
  exact ((h.2 i t m).resolve_left q).2

#print axioms sheetSeen
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits

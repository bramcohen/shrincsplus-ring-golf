import Uniform2754OutsideTripleOverlapUnique
import Uniform2754OutsideTripleOwnerBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
variable {n j : ℕ} {k : Fin 3} {a : Bucket n} {r : Ticket}

theorem tightBook (k : Fin 3) (r : Ticket) (hj : j ≤ 27) :
    ∃ C : Finset (Sheet n j), covers k r C ∧ ∀ s∈C,s.D.Tight j s.T := by
  let X := {a : Bucket n // deepAt j k n a r}
  have one (x : X) : ∃ s : Sheet n j,s.D.along k r x.val ∧
      (∀ t∈s.T, repair t k n x.val r) ∧ s.D.Tight j s.T := by
    obtain ⟨D,T,h,u,v,w,l,d,_⟩ := Traffic.tightCover hj x.property
    exact ⟨⟨D,T,h,u,w.coverSlot⟩,⟨l,d⟩,v,w⟩
  choose f ok using one
  refine ⟨univ.image f,?_,?_⟩
  · intro a ha
    exact ⟨f ⟨a,ha⟩,mem_image_of_mem f (mem_univ _),(ok ⟨a,ha⟩).1,(ok ⟨a,ha⟩).2.1⟩
  intro s hs
  obtain ⟨x,_,rfl⟩ := mem_image.mp hs
  exact (ok x).2.2

namespace Sheet

def assign (s : Sheet n j) (u : Fin j) : Option (Fin n) :=
  if h : ∃ i,u.val ∈ s.D.times i then some (Classical.choose h) else none

theorem some_iff (s : Sheet n j) (u : Fin j) (i : Fin n) :
    s.assign u = some i ↔ u.val ∈ s.D.times i := by
  unfold assign
  split
  · rename_i h
    have m := Classical.choose_spec h
    rw [Option.some.injEq]
    refine ⟨fun eq => eq ▸ m,fun hi => ?_⟩
    exact card_le_one.mp (s.D.single u.val) _ (mem_filter.mpr ⟨mem_univ _,m⟩)
      i (mem_filter.mpr ⟨mem_univ _,hi⟩)
  rename_i h
  simp [show u.val ∉ s.D.times i from fun e => h ⟨i,e⟩]

theorem none_iff (s : Sheet n j) (hs : s.D.Tight j s.T) (u : Fin j) :
    s.assign u = none ↔ u.val ∈ s.T := by
  constructor
  · intro eq
    rcases s.complete u.val u.isLt with h|⟨i,e⟩
    · exact h
    exact False.elim (by have g := (s.some_iff u i).mpr e; rw [eq] at g; contradiction)
  intro m
  unfold assign
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h
    exact False.elim (hs.free i u.val hi m)
  rfl

private theorem sorted_eq {T U : List ℕ} (ht : T.Pairwise (· > ·))
    (hu : U.Pairwise (· > ·)) (eq : ∀ t,t ∈ T ↔ t ∈ U) : T=U := by
  induction T generalizing U with
  | nil =>
    cases U with
    | nil => rfl
    | cons u us => have := eq u; simp at this
  | cons t ts ih =>
    cases U with
    | nil => have := eq t; simp at this
    | cons u us =>
      obtain ⟨a,b⟩ := List.pairwise_cons.mp ht
      obtain ⟨c,d⟩ := List.pairwise_cons.mp hu
      have e : t=u := by
        rcases List.mem_cons.mp ((eq t).mp List.mem_cons_self) with e|e
        · exact e
        rcases List.mem_cons.mp ((eq u).mpr List.mem_cons_self) with g|g
        · exact g.symm
        exact False.elim ((c t e).not_ge (a u g).le)
      subst u
      congr 1
      apply ih b d
      intro l
      by_cases h : l=t
      · subst l
        have f : t∉ts := fun ht => lt_irrefl _ (a t ht)
        have g : t∉us := fun hu => lt_irrefl _ (c t hu)
        simp [f,g]
      simpa only [List.mem_cons,h,false_or] using eq l

theorem assign_inj {s q : Sheet n j} (hs : s.D.Tight j s.T) (hq : q.D.Tight j q.T)
    (ls : s.D.Live k r a) (lq : q.D.Live k r a) (eq : s.assign = q.assign) : s=q := by
  have times : s.D.times = q.D.times := by
    funext i
    ext u
    by_cases hu : u<j
    · exact (s.some_iff ⟨u,hu⟩ i).symm.trans (by rw [eq]; exact q.some_iff _ i)
    exact iff_of_false (fun e => hu (hs.limitSlot i u e)) (fun e => hu (hq.limitSlot i u e))
  have ds := hs.unique hq ls lq times
  have ts : s.T = q.T := by
    apply sorted_eq s.sorted q.sorted
    intro u
    by_cases hu : u<j
    · exact (s.none_iff hs ⟨u,hu⟩).symm.trans (by rw [eq]; exact q.none_iff hq _)
    exact iff_of_false (fun e => hu (s.pre u e)) (fun e => hu (q.pre u e))
  rcases s with ⟨D,T,_,_,_⟩
  rcases q with ⟨E,U,_,_,_⟩
  change D=E at ds
  change T=U at ts
  subst E U
  rfl

#print axioms assign_inj
#print axioms tightBook
end Sheet
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior

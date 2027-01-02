import Uniform2754HighSourceOwners
import Alias29CoverSeparate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
section
variable {n t h : ℕ} {xs : List (Cover.Mark (Fin n))} {f : FrameOf} {p : Tapes (Fin n)}

def repeatedSet (xs : List (Cover.Mark (Fin n))) := (owners xs).filter (returns xs)

theorem census (e : Cover.Complete f p t h xs) (hh : h≤11) :
    xs.length=(owners xs).card+(repeatedSet xs).card := by
  let first := fun z : Cover.Mark (Fin n) => z=heads xs z.key
  let L := xs.toFinset.filter first
  let R := xs.toFinset.filter (fun z => ¬first z)
  have left : L.image Cover.Mark.key=owners xs := by
    ext a
    constructor
    · intro q
      obtain ⟨z,hz,rfl⟩ := mem_image.mp q
      exact owns (List.mem_toFinset.mp (mem_filter.mp hz).1)
    intro g
    obtain ⟨m,key,_⟩ := headSpec a g
    exact mem_image.mpr ⟨heads xs a,mem_filter.mpr ⟨List.mem_toFinset.mpr m,
      by unfold first;rw [key]⟩,key⟩
  have right : R.image Cover.Mark.key=repeatedSet xs := by
    ext a
    constructor
    · intro q
      obtain ⟨z,hz,rfl⟩ := mem_image.mp q
      obtain ⟨m,d⟩ := mem_filter.mp hz
      have u := List.mem_toFinset.mp m
      have w := (atMostTwo e hh z.key (owns u) z u rfl).resolve_left d
      exact mem_filter.mpr ⟨owns u,w.1⟩
    intro g
    obtain ⟨z,m,key,q⟩ := (mem_filter.mp g).2
    refine mem_image.mpr ⟨z,mem_filter.mpr ⟨List.mem_toFinset.mpr m,?_⟩,key⟩
    intro eq
    unfold first at eq
    rw [key] at eq
    rw [eq] at q
    omega
  have il : Set.InjOn (@Cover.Mark.key (Fin n)) ↑L := by
    intro x hx y hy eq
    exact (mem_filter.mp hx).2.trans ((congrArg (heads xs) eq).trans (mem_filter.mp hy).2.symm)
  have ir : Set.InjOn (@Cover.Mark.key (Fin n)) ↑R := by
    intro x hx y hy eq
    have step (z : Cover.Mark (Fin n)) (hz : z ∈ R) :
        z.i=10 ∧ f.marker p t 10 z.x z.key := by
      obtain ⟨m,d⟩ := mem_filter.mp hz
      have u := List.mem_toFinset.mp m
      have w := (atMostTwo e hh z.key (owns u) z u rfl).resolve_left d
      have b := (Cover.Band.Trail.after _ e _ u).1.2
      rw [w.2.1] at b
      exact ⟨w.2.1,b⟩
    obtain ⟨i,a⟩ := step x hx
    obtain ⟨j,b⟩ := step y hy
    rw [eq] at a
    have z := Cover.sameTime a b le_rfl
    cases x;cases y;simp_all
  have nd : xs.Nodup := List.Nodup.of_map _ (Cover.Band.Trail.unique _ e)
  rw [←left,←right,card_image_iff.mpr il,card_image_iff.mpr ir]
  exact (List.toFinset_card_of_nodup nd).symm.trans (card_filter_add_card_filter_not first).symm
#print axioms census
end

variable {n t h : ℕ} {xs : List (Cover.Mark (Fin n))} {f : FrameOf} {p : Tapes (Fin n)}

theorem twoExtra (e : Cover.Complete f p t h xs) (hh : h≤11) :
    xs.length ≤ (owners xs).card+2 := by
  by_cases height : h=11
  · subst h
    have inj := Cover.roleUnique (f:=f) (p:=p) (t:=t) xs.get
      (fun i => (Cover.Band.Trail.after _ e _ (List.get_mem xs i)).1)
      (Cover.Band.injectLeft e) (Cover.Band.inject e)
    let K := (owners xs).disjSum (univ : Finset Bool)
    have m (i : Fin xs.length) : Cover.role (xs.get i) ∈ K := by
      unfold K Cover.role
      split_ifs <;> simp
      exact owns (List.get_mem xs i)
    have u : (univ : Finset (Fin xs.length)).card ≤ K.card :=
      card_le_card_of_injOn _ (fun i _ => m i) inj.injOn
    simpa [K] using u
  have empty : repeatedSet xs=∅ := by
    apply eq_empty_of_forall_notMem
    intro a q
    exact height (returnInfo e hh a (mem_filter.mp q).2).2.1
  rw [census e hh,empty,card_empty]
  omega

theorem returnCount (e : Cover.Complete f p t h xs) (hh : h≤11) :
    (repeatedSet xs).card≤2 := by
  have a := census e hh
  have b := twoExtra e hh
  omega

theorem atMostLoad (e : Cover.Complete f p t h xs) (hh : h≤11) :
    xs.length ≤ n+2 := by
  have h₁ := twoExtra e hh
  have h₂ := card_le_univ (owners xs)
  rw [Fintype.card_fin] at h₂
  omega
#print axioms returnCount
#print axioms atMostLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

import Uniform2754HighSourceCensus
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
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

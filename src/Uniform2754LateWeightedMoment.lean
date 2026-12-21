import Uniform2754LateWeightedHistogram
import Uniform2754LateWeightedCache

/-! The compressed sum of products counts all targets with their original
multiplicity. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank

theorem fastBelow_mem {b z : ℕ} (h : z ∈ choices b) (m : ℕ) :
    fastBelow b z m = below b z m := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact fastBelow_eq b ⟨i,List.mem_range.mp hi⟩ m

theorem expand_sum (a : Target) (f : ℕ → ℕ) :
    (a.expand.map f).sum = a.copies * f a.wordId := by
  simp [Target.expand,List.sum_replicate]

theorem sum_expand (l : List Target) (f : ℕ → ℕ) :
    ((l.flatMap Target.expand).map f).sum = (l.map fun a => a.copies * f a.wordId).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,expand_sum,ih,List.map_cons,List.sum_cons]

theorem moment_eq {b : ℕ} {l : List Target} (h : checkTable b l) (ms : List ℕ)
    (bound : ∀ m ∈ ms, m < 16) :
    moment l ms = exactMoment b ms := by
  obtain ⟨eq,ok⟩ := (Bool.and_eq_true _ _).mp h
  have e := eq_of_beq eq
  unfold moment exactMoment
  rw [←e,sum_expand]
  congr 1
  apply List.map_congr_left
  intro a ha
  by_cases nz : a.copies = 0
  · simp [nz]
  have mem : a.wordId ∈ choices b := by
    rw [←e]
    exact List.mem_flatMap.mpr ⟨a,ha,by simp [Target.expand,nz]⟩
  have check := List.all_eq_true.mp ok a ha
  apply congrArg (a.copies * ·)
  apply congrArg List.prod
  apply List.map_congr_left
  intro m hm
  exact (eq_of_beq (List.all_eq_true.mp check m (List.mem_range.mpr (bound m hm)))).trans
    (fastBelow_mem mem m)

#print axioms moment_eq
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

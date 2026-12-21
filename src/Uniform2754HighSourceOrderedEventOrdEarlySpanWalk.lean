import Uniform2754HighSourceOrderedEventOrdEarlySpans
import Uniform2754HighSourceOrderedEventOrdEarlyWalk
import Uniform2754HighSourceOrderedEventOrdEarlyResidues

/-! The checked lengths cover a complete walk with no skipped or
duplicated sites. The last site of each span is reserved for a flag
or the return to the root. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def spanSites (x : Site) (s : Skeleton.Span) :=
  (walk (sh^[s.start] x) (s.gap+1)).map sh

theorem walk_join (x : Site) (m n : ℕ) :
    walk x (m+n) = walk x m ++ walk (sh^[m] x) n := by
  induction m generalizing x with
  | zero => simp [walk]
  | succ m ih =>
    rw [Nat.succ_add,walk_succ,walk_succ x m,ih,Function.iterate_succ_apply,List.cons_append]

theorem span_join (x : Site) (l : List Skeleton.Span) (i : ℕ) (hi : i ≤ 2049)
    (h : Skeleton.contiguous i l) (hu : ∀ s ∈ l, s.stop ≤ 2049) :
    (l.map (spanSites x)).flatten = (walk (sh^[i] x) (2049-i)).map sh := by
  induction l generalizing i with
  | nil =>
    have he : i = 2049 := by simpa [Skeleton.contiguous] using h
    simp [he,walk]
  | cons s l ih =>
    simp only [Skeleton.contiguous,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨rfl,h⟩ := h
    have hs := hu s (List.mem_cons_self ..)
    have hm : 2049 - s.start = (s.gap+1)+(2049-s.stop) := by
      unfold Skeleton.Span.stop at *; omega
    rw [List.map_cons,List.flatten_cons,ih s.stop hs h (fun y hy => hu y (List.mem_cons_of_mem _ hy)),
      hm,walk_join,List.map_append]
    have he : sh^[s.stop] x = sh^[s.gap+1] (sh^[s.start] x) := by
      rw [show s.stop = s.gap+1+s.start by unfold Skeleton.Span.stop; omega,Function.iterate_add_apply]
    rw [he]
    rfl

theorem span_cover (x : Site) (l : List Skeleton.Span) (h : Skeleton.contiguous 0 l) :
    (l.map (spanSites x)).flatten = (walk x 2049).map sh := by
  have aux (v : List Skeleton.Span) (i : ℕ) (hi : Skeleton.contiguous i v) :
      i ≤ 2049 ∧ ∀ s ∈ v, s.stop ≤ 2049 := by
    induction v generalizing i with
    | nil => simp [Skeleton.contiguous] at hi; simp [hi]
    | cons s v ih =>
      simp only [Skeleton.contiguous,Bool.and_eq_true,beq_iff_eq] at hi
      have hh := ih _ hi.2
      refine ⟨le_trans ?_ hh.1,?_⟩
      · rw [hi.1]; unfold Skeleton.Span.stop; omega
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hh.1
      exact hh.2 a ha
  exact span_join x l 0 (by decide) h (aux l 0 h).2

#print axioms span_cover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early

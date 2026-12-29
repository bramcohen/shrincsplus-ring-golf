import Uniform2752InteriorBandRemnant

/-! The g field of the minimal-interval enumeration counts the
uncovered cells. The subtraction truncates at overlapping arcs. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
open Finset
set_option autoImplicit false

def gapWalk (s : ℕ) : List Arc → ℕ
  | [] => 128-s
  | x :: xs => (lo x - s) + gapWalk (hi x) xs

theorem limits : ∀ x ∈ arcs, lo x ≤ hi x ∧ hi x ≤ 128 := by decide +kernel

theorem gap_count (xs : List Arc) (s : ℕ)
    (valid : ∀ x ∈ xs, x ∈ arcs)
    (inc : xs.Pairwise fun x y => lo x < lo y ∧ hi x < hi y)
    (start : ∀ x ∈ xs, s ≤ hi x) :
    gapWalk s xs = (Ico s 128 \ covered xs.toFinset).card := by
  induction xs generalizing s with
  | nil => simp [gapWalk,covered]
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp inc
    obtain ⟨lh,top⟩ := limits x (valid x (by simp))
    have sh := start x (by simp)
    have eq : Ico s 128 \ covered (x::xs).toFinset =
        Ico s (lo x) ∪ (Ico (hi x) 128 \ covered xs.toFinset) := by
      ext z
      have outside (hz : z ∈ covered xs.toFinset) : lo x < z := by
        obtain ⟨y,hy,mem⟩ := mem_biUnion.mp hz
        exact (first y (List.mem_toFinset.mp hy)).1.trans_le (mem_Ico.mp mem).1
      rw [List.toFinset_cons,covered,biUnion_insert]
      change z ∈ Ico s 128 \ (cells x ∪ covered xs.toFinset) ↔ _
      simp only [mem_sdiff,mem_union,mem_Ico,cells]
      by_cases hz : z ∈ covered xs.toFinset
      · have := outside hz
        simp [hz]; omega
      simp [hz]; omega
    have dis : Disjoint (Ico s (lo x)) (Ico (hi x) 128 \ covered xs.toFinset) := by
      refine disjoint_left.mpr fun z hz hz' => ?_
      exact (mem_Ico.mp hz).2.not_ge (lh.trans (mem_Ico.mp (mem_sdiff.mp hz').1).1)
    rw [gapWalk,eq,card_union_of_disjoint dis,Nat.card_Ico,
      ih _ (fun y hy => valid y (by simp [hy])) tail (fun y hy => (first y hy).2.le)]

theorem gap_exact {xs : List Arc} (h : Enumerated xs) :
    gapWalk 0 xs = (missing xs.toFinset).card := by
  rw [gap_count xs 0 h.valid h.increasing (by simp),missing,Nat.Ico_zero_eq_range]

#print axioms gap_exact
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large

import Uniform2752InteriorBandChainsRef

/-! The intervals used to compute reference masks are uncovered
by all arcs of the physical set. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals)
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem interval_gap (xs : List Arc) (v : ℕ)
    (valid : ∀ x ∈ xs, x ∈ arcs)
    (inc : xs.Pairwise fun x y => lo x < lo y ∧ hi x < hi y)
    (lower : ∀ x ∈ xs, v ≤ hi x)
    {iv : ℕ × ℕ} (mem : iv ∈ intervals v (xs.map index))
    {n : ℕ} (left : iv.1 ≤ n) (right : n < iv.2) :
    v ≤ n ∧ n < 128 ∧ ∀ x ∈ xs, n ∉ cells x := by
  induction xs generalizing v with
  | nil =>
    rw [List.map_nil,intervals] at mem
    split at mem
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨left,right,by simp⟩
    simp at mem
  | cons x xs ih =>
    have hx := valid x (by simp)
    have prior := (List.pairwise_cons.mp inc).1
    simp only [List.map_cons,intervals,Uniform2752InteriorBandSieveRef.lo,
      Uniform2752InteriorBandSieveRef.hi,at_index hx,record,List.mem_append] at mem
    rcases mem with here|later
    · split at here
      · obtain rfl := List.mem_singleton.mp here
        change n < lo x at right
        refine ⟨left,right.trans_le ((limits _ hx).1.trans (limits _ hx).2),?_⟩
        intro y hy h
        have l := (mem_Ico.mp h).1
        rcases List.mem_cons.mp hy with rfl|hy
        · exact right.not_ge l
        exact (right.trans (prior y hy).1).not_ge l
      simp at here
    obtain ⟨le,lt,no⟩ := ih (hi x) (fun y hy => valid y (by simp [hy]))
      (List.pairwise_cons.mp inc).2 (fun y hy => (prior y hy).2.le) later
    refine ⟨(lower x (by simp)).trans le,lt,?_⟩
    intro y hy h
    rcases List.mem_cons.mp hy with rfl|hy
    · exact le.not_gt (mem_Ico.mp h).2
    exact no _ hy h

theorem uncovered {S : Finset Arc} (h : Profile.Valid S)
    {iv : ℕ × ℕ} (mem : iv ∈ intervals 0 (encoded S))
    {n : ℕ} (left : iv.1 ≤ n) (right : n < iv.2) : n ∈ missing S := by
  have en := h.1.enumerated h.2.1 h.2.2
  obtain ⟨_,lt,no⟩ := interval_gap _ _ en.valid en.increasing (fun _ _ => Nat.zero_le _) mem left right
  refine mem_sdiff.mpr ⟨mem_range.mpr lt,?_⟩
  intro inS
  obtain ⟨x,hx,c⟩ := mem_biUnion.mp inS
  exact no _ (mem_ordered.mpr hx) c

#print axioms uncovered
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref

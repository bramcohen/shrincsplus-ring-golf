import Mathlib
/-!
The justified-core block identity (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, Mathlib only.

`sum_cover` : for pairwise disjoint blocks `B x` (`x in N`), all disjoint from `K0`,
`sum over T' subset K0 union (union of the blocks) with a chosen element in every block of prod_(c in T') w c
   = prod_(c in K0) (1 + w c) * prod_(x in N) (prod_(c in B x) (1 + w c) - 1)`.
This is the exact weight of the justified cores of nodes whose kid blocks are disjoint.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
noncomputable section

section Cover
variable {α ι : Type} [DecidableEq α] [DecidableEq ι] (w : α → ℚ) (B : ι → Finset α)

theorem sum_powerset_prod (K : Finset α) :
    ∑ T ∈ K.powerset, ∏ c ∈ T, w c = ∏ c ∈ K, (1 + w c) := by
  have h := Finset.prod_add w (fun _ => (1 : ℚ)) K
  have e : ∏ c ∈ K, (1 + w c) = ∏ c ∈ K, (w c + 1) :=
    Finset.prod_congr rfl fun c _ => by ring
  rw [e, h]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_const_one, mul_one]

theorem sum_cover :
    ∀ (N : Finset ι) (K0 : Finset α), (∀ x ∈ N, Disjoint (B x) K0) →
      (∀ x ∈ N, ∀ y ∈ N, x ≠ y → Disjoint (B x) (B y)) →
      ∑ T ∈ (K0 ∪ N.biUnion B).powerset,
          (if ∀ x ∈ N, ∃ c ∈ T, c ∈ B x then ∏ c ∈ T, w c else 0) =
        (∏ c ∈ K0, (1 + w c)) * ∏ x ∈ N, ((∏ c ∈ B x, (1 + w c)) - 1) := by
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro K0 _ _
    simp only [Finset.biUnion_empty, Finset.union_empty, Finset.prod_empty, mul_one]
    have e : ∀ T ∈ K0.powerset,
        (if ∀ x ∈ (∅ : Finset ι), ∃ c ∈ T, c ∈ B x then ∏ c ∈ T, w c else 0) = ∏ c ∈ T, w c := by
      intro T _
      rw [if_pos (fun x hx => absurd hx (Finset.notMem_empty x))]
    rw [Finset.sum_congr rfl e]
    exact sum_powerset_prod w K0
  | insert x N0 hx ih =>
    intro K0 hK0 hBB
    have hK0' : ∀ y ∈ N0, Disjoint (B y) K0 := fun y hy => hK0 y (Finset.mem_insert_of_mem hy)
    have hBB' : ∀ y ∈ N0, ∀ z ∈ N0, y ≠ z → Disjoint (B y) (B z) := fun y hy z hz hyz =>
      hBB y (Finset.mem_insert_of_mem hy) z (Finset.mem_insert_of_mem hz) hyz
    have hxK0 : Disjoint (B x) K0 := hK0 x (Finset.mem_insert_self x N0)
    have hxN0 : Disjoint (B x) (N0.biUnion B) := by
      rw [Finset.disjoint_biUnion_right]
      intro y hy
      exact hBB x (Finset.mem_insert_self x N0) y (Finset.mem_insert_of_mem hy)
        (fun h => hx (h ▸ hy))
    -- the two index sets
    set R : Finset α := K0 ∪ N0.biUnion B with hR
    set K : Finset α := K0 ∪ (insert x N0).biUnion B with hK
    have hKe : K = (K0 ∪ B x) ∪ N0.biUnion B := by
      rw [hK, Finset.biUnion_insert]
      ext c
      simp only [Finset.mem_union]
      tauto
    have hRx : Disjoint (B x) R := by
      rw [hR, Finset.disjoint_union_right]
      exact ⟨hxK0, hxN0⟩
    have hKR : ∀ T, T ⊆ K ∧ (∀ c ∈ T, c ∉ B x) ↔ T ⊆ R := by
      intro T
      constructor
      · rintro ⟨hT, hn⟩ c hc
        have h1 := hT hc
        rw [hKe, Finset.mem_union, Finset.mem_union] at h1
        rw [hR, Finset.mem_union]
        rcases h1 with (h | h) | h
        · exact Or.inl h
        · exact absurd h (hn c hc)
        · exact Or.inr h
      · intro hT
        refine ⟨fun c hc => ?_, fun c hc hb => ?_⟩
        · have h1 := hT hc
          rw [hR, Finset.mem_union] at h1
          rw [hKe, Finset.mem_union, Finset.mem_union]
          rcases h1 with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
        · exact Finset.disjoint_left.mp hRx hb (hT hc)
    -- first term: no condition on x, block x moved into the free part
    have hA := ih (K0 ∪ B x)
      (fun y hy => by
        rw [Finset.disjoint_union_right]
        refine ⟨hK0' y hy, ?_⟩
        exact (hBB x (Finset.mem_insert_self x N0) y (Finset.mem_insert_of_mem hy)
          (fun h => hx (h ▸ hy))).symm)
      hBB'
    have hB := ih K0 hK0' hBB'
    rw [← hKe] at hA
    -- decompose the indicator
    have hind : ∀ T : Finset α,
        (if ∀ y ∈ insert x N0, ∃ c ∈ T, c ∈ B y then ∏ c ∈ T, w c else 0) =
          (if ∀ y ∈ N0, ∃ c ∈ T, c ∈ B y then ∏ c ∈ T, w c else 0) -
          (if (∀ y ∈ N0, ∃ c ∈ T, c ∈ B y) ∧ (∀ c ∈ T, c ∉ B x) then ∏ c ∈ T, w c else 0) := by
      intro T
      by_cases h0 : ∀ y ∈ N0, ∃ c ∈ T, c ∈ B y
      · by_cases h1 : ∃ c ∈ T, c ∈ B x
        · have hall : ∀ y ∈ insert x N0, ∃ c ∈ T, c ∈ B y := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy
            · exact h1
            · exact h0 y hy
          have hn : ¬ ((∀ c ∈ T, c ∉ B x)) := by
            intro hh
            obtain ⟨c, hc, hcb⟩ := h1
            exact hh c hc hcb
          rw [if_pos hall, if_pos h0, if_neg (fun h => hn h.2)]
          ring
        · have hn : ∀ c ∈ T, c ∉ B x := by
            intro c hc hcb
            exact h1 ⟨c, hc, hcb⟩
          have hall : ¬ ∀ y ∈ insert x N0, ∃ c ∈ T, c ∈ B y := by
            intro hh
            exact h1 (hh x (Finset.mem_insert_self x N0))
          rw [if_neg hall, if_pos h0, if_pos ⟨h0, hn⟩]
          ring
      · have hall : ¬ ∀ y ∈ insert x N0, ∃ c ∈ T, c ∈ B y := by
          intro hh
          exact h0 (fun y hy => hh y (Finset.mem_insert_of_mem hy))
        rw [if_neg hall, if_neg h0, if_neg (fun h => h0 h.1)]
        ring
    rw [Finset.sum_congr rfl (fun T _ => hind T), Finset.sum_sub_distrib]
    -- the second sum is the sum over `R`
    have hsec : ∑ T ∈ K.powerset,
        (if (∀ y ∈ N0, ∃ c ∈ T, c ∈ B y) ∧ (∀ c ∈ T, c ∉ B x) then ∏ c ∈ T, w c else 0) =
        ∑ T ∈ R.powerset, (if ∀ y ∈ N0, ∃ c ∈ T, c ∈ B y then ∏ c ∈ T, w c else 0) := by
      rw [← Finset.sum_filter_add_sum_filter_not K.powerset (fun T => ∀ c ∈ T, c ∉ B x)]
      have hz : ∑ T ∈ K.powerset.filter (fun T => ¬ ∀ c ∈ T, c ∉ B x),
          (if (∀ y ∈ N0, ∃ c ∈ T, c ∈ B y) ∧ (∀ c ∈ T, c ∉ B x) then ∏ c ∈ T, w c else 0) = 0 := by
        refine Finset.sum_eq_zero fun T hT => ?_
        rw [Finset.mem_filter] at hT
        rw [if_neg (fun h => hT.2 h.2)]
      rw [hz, add_zero]
      have hfe : K.powerset.filter (fun T => ∀ c ∈ T, c ∉ B x) = R.powerset := by
        ext T
        rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
        exact hKR T
      rw [hfe]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hn : ∀ c ∈ T, c ∉ B x := fun c hc hb =>
        Finset.disjoint_left.mp hRx hb ((Finset.mem_powerset.mp hT) hc)
      by_cases h0 : ∀ y ∈ N0, ∃ c ∈ T, c ∈ B y
      · rw [if_pos ⟨h0, hn⟩, if_pos h0]
      · rw [if_neg (fun h => h0 h.1), if_neg h0]
    rw [hsec, hA, hB, Finset.prod_insert hx, Finset.prod_union hxK0.symm]
    ring

end Cover

#print axioms sum_powerset_prod
#print axioms sum_cover
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

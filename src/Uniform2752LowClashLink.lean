import Uniform2752LowClashAdapt
import Uniform2752TreeSites

/-! Link of the sites of a candidate tree to the cardinality hypotheses of
`LowClash.tree_low` (via `Reads.tree_of_reads`).  Draft, not built.

The sites `Trees.sites i` are exactly the CHARGED joins (`sites_size`: card = `charges i`),
positions `⟨d, k⟩ : Σ d : Fin 8, Fin (2^d)`; full joins (modulus 1) are not sites and carry no
`Reads`.  So the partition is `R` = depth 0 (the root, one position), `C` = the other sites,
`F = ∅` (`hF : 0 ≤ 1023`).  `Trees.groupCount` is therefore not needed here: the full joins would
need their own `LowJoin` family (not expressible as `Reads X i d`, whose modulus is `moduli i d`).
The full joins (modulus 1) are outside `Cover.other`, which is stated over the sites, i.e. the charged
joins only; a clash bound for them would be a separate statement over their own family.
Widths: `Reads.n = (widths i).get d.succ`, so the root has `2*10988 = 21976` (tree 2) and every
other depth at most `2 * (widths i).get 2` (`4964`), by a kernel check over `Fin 3 × Fin 8`. -/

namespace Uniform2752.LowClash
open Uniform2752.JoinTails Uniform2752.Trees Finset ShrincsGolfCandidate.Match
set_option autoImplicit false
noncomputable section
open scoped Classical

/-- Address counts by depth: root `≤ 21976`, other depths `≤ 4964`. -/
theorem width_by_depth : ∀ (i : Fin 3) (d : Fin 8),
    (d = 0 → 2 * (widths i).get d.succ ≤ 21976) ∧
    (d ≠ 0 → 2 * (widths i).get d.succ ≤ 4964) := by
  decide +kernel

/-- Two sites at depth 0 coincide (`Fin (2^0)` has one element). -/
theorem site_root_unique : ∀ a b : Site, a.1 = 0 → b.1 = 0 → a = b := by
  rintro ⟨d, k⟩ ⟨e, l⟩ hd he
  simp only at hd he
  subst hd he
  have h1 : k.val < 1 := by simpa using k.2
  have h2 : l.val < 1 := by simpa using l.2
  have : k = l := Fin.ext (by omega)
  rw [this]

/-- The root position is active in every tree. -/
theorem root_mem (i : Fin 3) :
    (⟨(0 : Fin 8), ⟨0, by norm_num⟩⟩ : Site) ∈ sites i := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  fin_cases i <;> decide

theorem sites_card_le (i : Fin 3) : (sites i).card ≤ 255 :=
  (card_le_univ (sites i)).trans site_count.le

/-- The partition `R = depth 0`, `C = deeper sites`, `F = ∅`, with all four counts. -/
theorem sites_partition (i : Fin 3) :
    ∃ R C F : Finset (sites i),
      (∀ a, a ∈ R ∨ a ∈ C ∨ a ∈ F) ∧ R.card ≤ 1 ∧ C.card ≤ 254 ∧ F.card ≤ 1023 ∧
      (∀ a ∈ R, a.val.1 = 0) ∧ (∀ a ∈ C, a.val.1 ≠ 0) ∧ F = ∅ := by
  refine ⟨univ.filter (fun a : sites i => a.val.1 = 0),
    univ.filter (fun a : sites i => a.val.1 ≠ 0), ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    by_cases h : a.val.1 = 0 <;> simp [h]
  · refine card_le_one.mpr ?_
    intro a ha b hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact Subtype.ext (site_root_unique _ _ ha hb)
  · let o : sites i := ⟨_, root_mem i⟩
    have sub : univ.filter (fun a : sites i => a.val.1 ≠ 0) ⊆ univ.erase o := by
      intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha
      refine mem_erase.mpr ⟨fun e => ha ?_, mem_univ _⟩
      rw [e]
    have := (card_le_card sub).trans_eq (card_erase_of_mem (mem_univ o))
    rw [card_univ, Fintype.card_coe] at this
    have := sites_card_le i
    omega
  · simp
  · intro a ha
    simpa using ha
  · refine ⟨?_, rfl⟩
    intro a ha
    simpa using ha

/-- Final statement: for ANY family of `Reads` over the sites of tree `i` (the type of `x j`
already fixes depth `j.1`, hence role and widths), the lowJoin network clash has probability
`≤ 2^-86`.  No hypothesis other than the per-image facts carried by `Reads` itself
(`pool.wide : 119 ≤ width` is a field of `Pool`). -/
theorem tree_low_sites {X : Type} [Fintype X] [DecidableEq X] (i : Fin 3)
    (x : (j : sites i) → Reads X i j.val.1) :
    pr (clash (M := fun j : sites i => 2 ^ (x j).pool.width)
      (fun j : sites i => (x j).lowJoin)) ≤ 1 / 2^86 := by
  obtain ⟨R, C, F, cov, hR, hC, hF, rR, rC, hFe⟩ := sites_partition i
  refine Reads.tree_of_reads (sites i) x R C F cov hR hC hF ?_ ?_ ?_
  · intro a ha
    rw [(x a).lowJoin_card]
    exact (width_by_depth i a.val.1).1 (rR a ha)
  · intro a ha
    rw [(x a).lowJoin_card]
    exact (width_by_depth i a.val.1).2 (rC a ha)
  · intro a ha
    rw [hFe] at ha
    exact absurd ha (Finset.notMem_empty a)

end

#print axioms width_by_depth
#print axioms site_root_unique
#print axioms root_mem
#print axioms sites_card_le
#print axioms sites_partition
#print axioms tree_low_sites

end Uniform2752.LowClash

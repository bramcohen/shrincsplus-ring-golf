import Uniform2754HighSourceOrderedEventOrdRunsOfSum
import Uniform2754HighSourceOrderedEventOrdChainRun
/-!
Runs are separated, disjoint, and are the chain-coordinate blocks of `run_cc_iff` (amine).
DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

Piece 3 of 4 for `runsOf` (stacked on `OrdRunsOfSum`, which is stacked on `OrdRunsOfDef`).

* `start_pred_not_mem` : the chain value just before a run is empty.
* `run_end_not_mem`    : the chain value just after a run is empty (`P` not the full cycle).  Together: runs are
  separated by at least one empty site.
* `runs_disjoint`      : two different (start, offset) pairs inside their runs give different chain values.
* `mem_block_iff`      : `z ∈ avIvl x l ∪ avIvl (sh x) l  <->  ∃ i < 2 l, cc z = (cc x + 2 - 2 l) + i`, i.e. the run of
  `l` sites per copy is the ascending block of `2 l` chain values starting at `c = cc x + 2 - 2 l` (`run_cc_iff` reindexed).
* `image_cc_run`       : the same for the image of the site set.
* `runLen_ge_of_block` : if `c - 1 ∉ P` and the `n` values `c, ..., c + n - 1` are in `P` then `n <= runLen P c`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem start_pred_not_mem {P : Finset (ZMod 2049)} {c : ZMod 2049} (hc : c ∈ startsOf P) : c - 1 ∉ P :=
  (mem_startsOf.1 hc).2

theorem run_end_not_mem {P : Finset (ZMod 2049)} (hP : P ≠ Finset.univ) (c : ZMod 2049) :
    c + (runLen P c : ZMod 2049) ∉ P :=
  runLen_not_mem hP c

theorem runs_disjoint {P : Finset (ZMod 2049)} {c c' : ZMod 2049} {i i' : ℕ}
    (hc : c ∈ startsOf P) (hc' : c' ∈ startsOf P) (hi : i < runLen P c) (hi' : i' < runLen P c')
    (he : c + (i : ZMod 2049) = c' + (i' : ZMod 2049)) : c = c' ∧ i = i' := by
  rcases le_total i' i with h | h
  · exact run_inj_aux hc hc' hi h he
  · obtain ⟨a, b⟩ := run_inj_aux hc' hc hi' h he.symm
    exact ⟨a.symm, b.symm⟩

theorem mem_block_iff {x z : Site} {l : ℕ} :
    z ∈ avIvl x l ∪ avIvl (sh x) l ↔
      ∃ i : ℕ, i < 2 * l ∧ cc z = (cc x + 2 - 2 * (l : ZMod 2049)) + (i : ZMod 2049) := by
  rw [run_cc_iff]
  constructor
  · rintro ⟨t, ht, hz⟩
    refine ⟨2 * l - 1 - t, by omega, ?_⟩
    have h : ((2 * l - 1 - t : ℕ) : ZMod 2049) + (t : ZMod 2049) + 1 = 2 * (l : ZMod 2049) := by
      have : (2 * l - 1 - t) + t + 1 = 2 * l := by omega
      have h2 := congrArg (fun n : ℕ => (n : ZMod 2049)) this
      push_cast at h2
      exact h2
    rw [hz]
    linear_combination (-1 : ZMod 2049) * h
  · rintro ⟨i, hi, hz⟩
    refine ⟨2 * l - 1 - i, by omega, ?_⟩
    have h : ((2 * l - 1 - i : ℕ) : ZMod 2049) + (i : ZMod 2049) + 1 = 2 * (l : ZMod 2049) := by
      have : (2 * l - 1 - i) + i + 1 = 2 * l := by omega
      have h2 := congrArg (fun n : ℕ => (n : ZMod 2049)) this
      push_cast at h2
      exact h2
    rw [hz]
    linear_combination h

theorem image_cc_run {x : Site} {l : ℕ} {w : ZMod 2049} :
    w ∈ (avIvl x l ∪ avIvl (sh x) l).image cc ↔
      ∃ i : ℕ, i < 2 * l ∧ w = (cc x + 2 - 2 * (l : ZMod 2049)) + (i : ZMod 2049) := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact mem_block_iff.1 hz
  · rintro ⟨i, hi, hw⟩
    obtain ⟨z, hz⟩ : ∃ z : Site, cc z = w := by
      refine ⟨⟨(1024 * w).val, ZMod.val_lt _⟩, ?_⟩
      have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
      have hz : zc (⟨(1024 * w).val, ZMod.val_lt _⟩ : Site) = 1024 * w := by
        unfold zc
        simp [ZMod.natCast_zmod_val]
      unfold cc
      rw [hz]
      linear_combination (-w) * h0
    exact ⟨z, mem_block_iff.2 ⟨i, hi, hz.trans hw⟩, hz⟩

theorem runLen_ge_of_block {P : Finset (ZMod 2049)} {c : ZMod 2049} {n : ℕ} (hn : n ≤ 2049)
    (h : ∀ j : ℕ, j < n → c + (j : ZMod 2049) ∈ P) : n ≤ runLen P c := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · omega
  · have := runLen_gt (P := P) (c := c) (i := n - 1) (by omega) (fun j hj => h j (by omega))
    omega

#print axioms start_pred_not_mem
#print axioms run_end_not_mem
#print axioms runs_disjoint
#print axioms mem_block_iff
#print axioms image_cc_run
#print axioms runLen_ge_of_block
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

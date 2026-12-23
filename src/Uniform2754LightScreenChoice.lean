import Alias29ColumnDice

/-! UNTESTED. One coin tape that does at least as well as the dice average, for one fixed objective.

The objective `F : Coins -> ENNReal` is a single function of the tape, chosen before the tape and the same for every message and every row (the key and the other draws are
averaged inside `F`, not maximised per draw). Then the average of `F` over the dice is at most `F tp` for some tape `tp` in the support of the dice. The proof is by finite support:
the support of `TS K` is finite (each coin is bounded by its index and all coins outside the listed positions are the default), the support is not empty because no mass is lost
to failure, and a maximum of `F` over a finite nonempty support dominates the average. No two different objectives are maximised together: a different objective needs a separate
use of the theorem and in general a different tape. Whether the actual objective, the won-gated credit averaged over the key and the digest table, is of this form is not
shown here. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal Classical
noncomputable section

/-- UNTESTED. Over a finite support, some supported point attains at least the average of any functional. -/
theorem exists_support_ge {alpha : Type} (p : ProbComp alpha) (hfin : (support p).Finite)
    (F : alpha → ℝ≥0∞) : ∃ x ∈ support p, expectedValue p F ≤ F x := by
  have hne : (support p).Nonempty := by
    by_contra hne
    have h1 := tsum_probOutput_eq_one' (probFailure_of_liftM_PMF p)
    have h0 : ∀ x, Pr[= x | p] = 0 := fun x =>
      probOutput_eq_zero_of_not_mem_support (fun hx => hne ⟨x,hx⟩)
    simp [h0] at h1
  obtain ⟨x,hx,hmax⟩ := Set.exists_max_image (support p) F hfin hne
  exact ⟨x,hx,expectedValue_le_of_support fun y hy => hmax y hy⟩

/-- UNTESTED. Outside the listed positions a sampled function is the default. -/
theorem sampleFnD_default {alpha beta : Type} [DecidableEq alpha] (L : List alpha) (dflt : beta)
    (m : alpha → ProbComp beta) {f : alpha → beta}
    (hf : f ∈ support (sampleFnD L dflt m)) : ∀ x, x ∉ L → f x = dflt := by
  induction L generalizing f with
  | nil =>
    intro x _
    simp only [sampleFnD, support_pure, Set.mem_singleton_iff] at hf
    rw [hf]
  | cons a rest ih =>
    simp only [sampleFnD, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hf
    obtain ⟨v,hv,g,hg,rfl⟩ := hf
    intro x hx
    have ne : x ≠ a := fun e => hx (e ▸ List.mem_cons_self)
    rw [Function.update_of_ne ne]
    exact ih hg x (fun h => hx (List.mem_cons_of_mem a h))

/-- UNTESTED. Each supported coin is at most its second index. -/
theorem TS_coin_le (K : ℕ) {tp : Coins} (h : tp ∈ support (TS K)) (k : ℕ × ℕ)
    (hk : k ∈ tapeList K) : tp k ≤ k.2 := by
  have hs : tp k ∈ support (coinLaw k) := mem_support_sampleFnD _ _ _ h k hk
  simp only [coinLaw, support_map, Set.mem_image] at hs
  obtain ⟨x,-,hx⟩ := hs
  rw [← hx]
  exact Nat.lt_succ_iff.mp x.isLt

/-- UNTESTED. The support of the dice tape is finite. -/
theorem support_TS_finite (K : ℕ) : (support (TS K)).Finite := by
  let iota := ↥((tapeList K).toFinset)
  let res : Coins → iota → ℕ := fun f i => f i.1
  refine Set.Finite.of_finite_image (f := res) ?_ ?_
  · refine Set.Finite.subset (Set.Finite.pi (t := fun _ : iota => Set.Iio K) fun _ => Set.finite_Iio K) ?_
    rintro _ ⟨f,hf,rfl⟩ i _
    have hk : i.1 ∈ tapeList K := List.mem_toFinset.mp i.2
    have hlt : i.1.2 < K := by
      have h2 : i.1.1 < K ∧ i.1.2 < K := by
        obtain ⟨⟨a, b⟩, hab⟩ : ∃ p : ℕ × ℕ, p = i.1 := ⟨_, rfl⟩
        rw [← hab] at hk ⊢
        simpa [tapeList, List.mem_product, List.mem_range] using hk
      exact h2.2
    exact lt_of_le_of_lt (TS_coin_le K hf i.1 hk) hlt
  · intro f hf g hg e
    funext k
    by_cases hk : k ∈ tapeList K
    · exact congrFun e ⟨k,List.mem_toFinset.mpr hk⟩
    · rw [sampleFnD_default _ _ _ hf k hk,sampleFnD_default _ _ _ hg k hk]

/-- UNTESTED. For one fixed objective on tapes, some supported dice tape is at least the dice average; the objective is not maximised per draw. -/
theorem exists_dice_tape (a : Player) (sk : SecretKey) (F : Coins → ℝ≥0∞) :
    ∃ tp ∈ support (dice a sk), expectedValue (dice a sk) F ≤ F tp :=
  exists_support_ge (dice a sk) (support_TS_finite _) F

#print axioms exists_support_ge
#print axioms support_TS_finite
#print axioms exists_dice_tape
end
end Short2755.Primary.RootGame.Alias29.External.Projection

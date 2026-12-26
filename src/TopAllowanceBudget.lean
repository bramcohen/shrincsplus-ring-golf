import TopAllowanceTree
import Top2752Blocks
import KeygenSearchBudget

/-! Apply the HT3 sample price to the ordinary keygen budget test.
The split and the comparison with the scan on the real table remain
explicit hypotheses. -/

namespace Uniform2752.Top.Allowance
open RootRead ShrincsGolf Alias29.Contest Alias29.U2752.Keygen Finset BigOperators
open scoped Classical
set_option autoImplicit false

/-- The same rounded numerator also fits the next tighter test. -/
theorem permit : Search.Permit Search.prefixCost 18 numerator := by
  by_contra h
  have h17 := (Search.extra_seventeen numerator).mpr (by decide)
  have lo := ((Search.exactly_seventeen numerator).mp ⟨h17, h⟩).1
  exact (by decide : ¬ 27404423184749043829 ≤ numerator) lo

/-- Project away unused randomness and zero the price on exceptional
draws. No conditioning on the successful runs is required. -/
private theorem restrict_price {Ω P A : Type} [Fintype Ω] [Fintype P] [Nonempty P] [Fintype A]
    (sample : Ω ≃ P × A) (good : Ω → Prop) (early : A → ℕ)
    (price : (𝔼 a, z ^ early a) ≤ (numerator : ℝ)/scale) :
    lazyPrice good (fun ω => early (sample ω).2) ≤ (numerator : ℝ)/2^64 := by
  have eq : (𝔼 ω, z ^ early (sample ω).2) = 𝔼 a, z ^ early a := by
    rw [Fintype.expect_equiv sample _ (fun p => z ^ early p.2) (fun _ => rfl),
      ← univ_product_univ, expect_product]
    simp
  rw [← show (scale : ℝ) = 2^64 by norm_num [scale]]
  refine le_trans ?_ (eq.trans_le price)
  apply expect_le_expect
  intro ω _
  split
  · exact le_rfl
  · exact pow_nonneg (zero_le_one.trans RootRead.one_le) _

theorem masked {Ω P : Type} [Fintype Ω] [Fintype P] [Nonempty P]
    (sample : Ω ≃ P × experiment.Ω) (good : Ω → Prop) :
    lazyPrice good (fun ω => reads (sample ω).2 - 412) ≤ (numerator : ℝ)/2^64 := by
  let _ := experiment.finite
  exact restrict_price sample good (fun a => reads a - 412) search_price

#print axioms permit
#print axioms masked
end Uniform2752.Top.Allowance

namespace Alias29.U2752.Keygen
open ShrincsGolf Alias29.Contest OracleComp
open Alias29.Images.FieldTree (Node)
open Uniform2752.Top Uniform2752.Top.Allowance
set_option autoImplicit false

/-- Reduce the executable obligation to a comparison of scan costs.
The first 412 draws are included in both the fixed charge and the
raw sample, so subtract them exactly once. On exceptional paths the
two-pass cap is in addition to the first draws and the surcharge. -/
theorem Local.allowance_budget {Pad Ω P : Type} [Fintype Pad] [Nonempty Pad] [Fintype Ω]
    [Fintype P] [Nonempty P] {s : Submission} {b : Budget} {d : Plan (Node × Node)}
    {sk : SecretKey} (path : Local s b d sk) (fits : b.bound < CYCLE_LIMIT)
    (scan : Top.Scan) (model : d.tree sk = Top.root scan sk)
    (D : Finset Query) (covers : footprint (liftM (d.tree sk) : OracleComp World _) ⊆ D)
    (split : (D → BitVec 256) × Pad ≃ Ω) (x : ∀ i : Site, Draw Ω i)
    (sample : Ω ≃ P × experiment.Ω) (good : Ω → Prop)
    (usual : ∀ ω, good ω →
      Top.scanBlocks scan sk (extend D ∅ (split.symm ω).1) ≤ 18 + reads (sample ω).2)
    (rare : ∀ ω, ¬ good ω → Exceptional x ω)
    (cap : ∀ ω, ¬ good ω →
      Top.scanBlocks scan sk (extend D ∅ (split.symm ω).1) ≤ 412 + 18 + twoPass) :
    s.budgetMoment sk .keygen BUDGET_KEYGEN ≤ (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER := by
  refine path.search_budget fits D covers split x _ good ?_ rare ?_ (masked sample good) permit
  · intro ω h
    rw [model, Top.root_blocks, show Search.prefixCost = 381135 by decide +kernel]
    have := usual ω h
    omega
  · intro ω h
    rw [model, Top.root_blocks, show Search.prefixCost = 381135 by decide +kernel]
    have := cap ω h
    omega

#print axioms Local.allowance_budget
end Alias29.U2752.Keygen

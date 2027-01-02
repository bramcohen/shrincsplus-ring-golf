import Uniform2754LateSurvivalState
/-!
The census cost of a region is a function of its release data (danieljperry-c1, survival route,
step 2 of `Uniform2754LateSurvivalKernelPlan.md`; the cost lemma primary asked for first).

`regionWeight = probability H * (leave v (exactSnapshot v).keep).cost`, and `exactSnapshot` takes
its `keep` from `premiumSelection`, a choice.  The choice drops out exactly, not only up to a
bound: `premiumSelection` keeps, in every 4-date block that holds an extra (a release with
`|d| ≠ 1`), one extra of maximal fee, and fees of extras are 2 (`|d| = 2`) or 4.  So the product of
kept fees is `∏ blockFee` over the blocks holding an extra, where `blockFee` is 4 if the block
holds an extra with `|d| ≠ 2` and 2 otherwise, and

  `cost = (∏ i ∈ R, priorFee (d i)) / ∏ β ∈ blocks with an extra, blockFee β`   (`cost_eq`).

The cost therefore factors over the 4-date blocks of release dates, which is what lets the block
kernel carry it one window at a time.  Complete proof.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Alive

/-- The fee kept back in block `β`: the largest fee of an extra released in it. -/
def blockFee (R : Finset (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ) (β : ℕ) : ℚ :=
  if ∃ i ∈ R, (d i).natAbs ≠ 1 ∧ (r i - 1) / 4 = β ∧ (d i).natAbs ≠ 2 then 4 else 2

/-- The blocks that hold an extra. -/
def extraBlocks (R : Finset (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ) : Finset ℕ :=
  (R.filter fun i => (d i).natAbs ≠ 1).image fun i => (r i - 1) / 4

/-- The census cost, from release data alone. -/
def costOf (R : Finset (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ) : ℚ :=
  (∏ i ∈ R, (priorFee (d i) : ℚ)) / ∏ β ∈ extraBlocks R r d, blockFee R r d β

variable (v : Population k n j x)

theorem feeAt_extra {a : Fin n} (ha : a ∈ extras v) :
    feeAt v a = if (v.d a).natAbs = 2 then 2 else 4 := by
  obtain ⟨hr, h1⟩ := mem_filter.mp ha
  unfold feeAt priorFee
  rw [if_pos hr, if_neg h1]
  split <;> norm_num

/-- **The cost is choice-independent.** -/
theorem cost_eq : (leave v (exactSnapshot v).keep).cost = costOf v.R v.r v.d := by
  have spec := (premiumSelection v).choose_spec
  have hk : (exactSnapshot v).keep = (premiumSelection v).choose := rfl
  rw [leave_cost, hk]
  set keep := (premiumSelection v).choose with hkeep
  obtain ⟨sub, inj, best⟩ := spec
  have top : (∏ i, feeAt v i) = ∏ i ∈ v.R, (priorFee (v.d i) : ℚ) := by
    unfold feeAt
    rw [prod_ite_mem, univ_inter]
  have img : keep.image (blockId v) = extraBlocks v.R v.r v.d := by
    ext β
    constructor
    · intro h
      obtain ⟨a, ha, e⟩ := mem_image.mp h
      exact mem_image.mpr ⟨a, sub ha, e⟩
    · intro h
      obtain ⟨i, hi, e⟩ := mem_image.mp h
      obtain ⟨a, ha, eb, _⟩ := best i hi
      exact mem_image.mpr ⟨a, ha, eb.trans e⟩
  have bot : (∏ a ∈ keep, feeAt v a) = ∏ β ∈ extraBlocks v.R v.r v.d, blockFee v.R v.r v.d β := by
    rw [←img, prod_image (fun a ha b hb e => inj ha hb e)]
    apply prod_congr rfl
    intro a ha
    have hae := sub ha
    rw [feeAt_extra v hae]
    unfold blockFee
    by_cases w : ∃ i ∈ v.R, (v.d i).natAbs ≠ 1 ∧ (v.r i - 1) / 4 = blockId v a ∧ (v.d i).natAbs ≠ 2
    · rw [if_pos w]
      obtain ⟨i, hr, h1, hb, h2⟩ := w
      have hie : i ∈ extras v := mem_filter.mpr ⟨hr, h1⟩
      obtain ⟨a', ha', eb, le⟩ := best i hie
      have same : a' = a := inj ha' ha (eb.trans hb)
      rw [same, feeAt_extra v hie, feeAt_extra v hae, if_neg h2] at le
      split at le
      · norm_num at le
      · rename_i h
        rw [if_neg h]
    · rw [if_neg w]
      have h2 : (v.d a).natAbs = 2 := by
        by_contra h
        exact w ⟨a, (mem_filter.mp hae).1, (mem_filter.mp hae).2, rfl, h⟩
      rw [if_pos h2]
  rw [top, bot]
  rfl

/-- The region weight in pattern form. -/
theorem regionWeight_eq (k : Fin 3) (hn : 0 < n) (hj : j < 44) (x : Ticket) (H : Region n) :
    regionWeight k hn hj x H = probability H *
      costOf (representative k hn hj x H).R (representative k hn hj x H).r
        (representative k hn hj x H).d := by
  unfold regionWeight
  simp only [cost_eq]

#print axioms cost_eq
#print axioms regionWeight_eq

end Alive
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full

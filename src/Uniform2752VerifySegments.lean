import VerificationStages

/-! DRAFT (unchecked, no toolchain). Checklist 1.5.3 / 3.6 / 3.0.6-7, risk R6.
Mask accounting of `VerifyPlan` at 2,752 and the segment-decomposition obligations for
malformed inputs. Names are those on origin/main (VerificationBlockCount, VerificationStages,
VerificationWholeRun, VerificationSegment). Image-dependent parts are hypotheses only. -/

set_option autoImplicit false

namespace Alias29.U2752.Draft
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.U2752 (VerifyPlan Phases CheckedPath CheckedVerify)
open Alias29.U2752.VerifyStages (Obligations Tail)

/-- A plan with the mask read as in `maskBit`: bit i set = leaf i is doubled. -/
def planOf (m : Nat) (d : Fin 4 → Nat) : VerifyPlan := ⟨d, VerifyPlan.maskBit m⟩

/-! ### A. Mask accounting (all 16 masks; no big numeral beyond 2,259) -/

/-- Closed form for every mask: blocks = 597 + digitSum - singles. -/
theorem planOf_accounting (m : Nat) (d : Fin 4 → Nat) :
    (planOf m d).blocks + (planOf m d).singles = 597 + (planOf m d).digitSum :=
  VerifyPlan.accounting (planOf m d)

/-- Per-mask digit-sum ceiling that keeps the plan within 2,257 blocks. -/
theorem planOf_fits (m : Nat) (d : Fin 4 → Nat) :
    (planOf m d).blocks ≤ 2257 ↔ (planOf m d).digitSum ≤ 1660 + (planOf m d).singles :=
  VerifyPlan.fits_iff (planOf m d)

/-- Singles per mask 0..15 (script: scripts/verify_mask_accounting.py). -/
theorem singles_table : ∀ m : Fin 16, ∀ d : Fin 4 → Nat,
    (planOf m.val d).singles =
      [4,3,3,2,3,2,2,1,3,2,2,1,2,1,1,0].getD m.val 0 := by
  intro m d; revert m; decide +kernel

/-- Ceiling on the digit sum per mask: 1660 + singles. -/
theorem ceiling_table : ∀ m : Fin 16, 1660 + (planOf m.val (fun _ => 0)).singles =
    [1664,1663,1663,1662,1663,1662,1662,1661,1663,1662,1662,1661,1662,1661,1661,1660].getD m.val 0 := by
  decide +kernel

/-- The 2,752 candidate (sums 435/396/434/397, mask 6): exactly 2,257, zero spare (R6). -/
theorem candidate_zero_spare :
    VerifyPlan.candidate.blocks = 2257 ∧ VerifyPlan.candidate.digitSum = 1662 ∧
    VerifyPlan.candidate.singles = 2 := by
  have := VerifyPlan.candidate_counts
  exact ⟨this.2.2.1, this.1, this.2.1⟩

/-- Same sums with every leaf doubled: two blocks over (2,259). -/
theorem candidate_all_doubled :
    (planOf 15 VerifyPlan.candidate.digits).blocks = 2259 := by decide +kernel

/-- 2,753 fallback sums (436/396/434/397) do NOT fit 2,752 at mask 6: 2,258. Compare
`VerifyPlan.crosscheck`: `fallback.blocks = 2258`. So checklist 1.2's 436 is a 2,753 value;
the 2,752 verify plan uses 435. -/
theorem fallback_over : VerifyPlan.fallback.blocks = 2258 := VerifyPlan.crosscheck.2.1

/-! ### B. Worst-case decomposition for malformed inputs -/

/-- Stage list of the candidate for any raw (col,row): total never above 2,257 - 1 - 544
(`VerifyPlan.total`, `raw_bound`); no range check on col/row is assumed. -/
theorem candidate_stage_total (col row : Nat) :
    1 + Cycles.ring + (VerifyPlan.candidate.stages col row).sum = 2257 := by
  rw [VerifyPlan.total]; exact VerifyPlan.candidate_counts.2.2.1

/-- Even a mistaken short-path test at HT0/HT2 cannot raise the total. -/
theorem candidate_raw_bound (x₀ col x₂ row : Nat) :
    1 + Cycles.ring + VerifyPlan.root col row +
      VerifyPlan.candidate.layer 0 (VerifyPlan.short 0 x₀) + VerifyPlan.candidate.layer 1 (VerifyPlan.short 1 col) +
      VerifyPlan.candidate.layer 2 (VerifyPlan.short 2 x₂) + VerifyPlan.candidate.layer 3 (VerifyPlan.short 3 row) + 3
      ≤ 2257 := by
  have := VerifyPlan.raw_bound VerifyPlan.candidate x₀ col x₂ row
  rw [VerifyPlan.candidate_counts.2.2.1] at this; exact this

/-- Malformed-input segment classes. Each class is a way a path leaves the nominal schedule;
the image must provide a `Segment`/`Phases` witness whose block bound is at most the
remaining stage allowance. `Obligations` already covers all of them with a closed digest path,
so only the three "continue" classes need witnesses. -/
inductive Exit
  | digestHalt        -- closed in the first HASH (blocks <= 1): `VerifyStages.closed`
  | earlyReject       -- reject/fault inside a stage: prefix cost only, tail skipped
  | fuelCut           -- instruction limit inside a stage (`Segment.Within`)
  | fullPath          -- reaches `finish` with all 2,257 blocks

/-- Worst case over all inputs. Hypotheses: for every input the image supplies `Obligations`
(this is the whole image content); conclusion: compression count <= 2,257 on every input,
including malformed ones (3.0.7). -/
theorem worst_case_2257 {s : Submission} (hs : s.sizes = size) {o : Nat}
    (local_proof : ∀ input : Input s.sizes .verify,
      Obligations (s.image .verify) VerifyPlan.candidate (initialState s .verify input) o)
    (h : Hash) (input : Input s.sizes .verify) :
    (evalWithAnswerFn h (s.run .verify input)).compressions ≤ 2257 := by
  have paths := VerifyStages.checked local_proof
  have := verify_count_input_independent (s := s) (p := VerifyPlan.candidate)
    (fun input => ⟨o, paths input⟩) h input
  rw [VerifyPlan.candidate_counts.2.2.1] at this
  exact this

/-! ### C. Hypotheses to be discharged on the 2,752 image (not provable here)
1. `local_proof` above: for every `Input s.sizes .verify` a first segment of <= 1 block
   (digest), then for each continuing state coordinates `col row` and a `Tail` whose
   ordinary-cycle sum is within `rest` (`VerifyStages.digest`).
2. Per layer l: `Layer.chains` over the actual unrank (bound = sum of decoded digits, from the
   rank decoder for an in-range word; earlier exit smaller), `Layer.leaf` (one block, plus a
   second iff `doubled l`; mask 6 = layers 1,2), `Layer.path` (`depth i shallow`).
3. `o <= 256990` for the full ordinary allowance (`cycle_room`, `candidate_limits`).
4. Digit sum 1662 is a property of the image's rank tables (435+396+434+397); a decoder
   that accepted a larger sum on a malformed word would break the chain bound: the chain
   stage must reject before spending more than `p.digits i` blocks.
-/

#print axioms planOf_accounting
#print axioms singles_table
#print axioms candidate_zero_spare
#print axioms candidate_stage_total
#print axioms candidate_raw_bound
#print axioms worst_case_2257
end Alias29.U2752.Draft

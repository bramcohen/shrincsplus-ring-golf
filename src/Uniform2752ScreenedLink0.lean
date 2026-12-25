import Uniform2752OwnerRow
import Uniform2752Judge
import Uniform2752JudgeAnswer

/-! Statement and proofs; built by the lead before landing.

`ScreenedLink t` (`Uniform2752OwnerRow`) proved, so `owner_none_covered_screened` needs no `ScreenedLink` hypothesis.

The proof follows `ok_iff` / `refused_iff` of `Alias29ColumnFamilyCheck` with the rank set swapped. Source side:
`Uniform2752.JudgeAll.judgeAll_ok_iff` / `judgeAll_bad_iff` (`Uniform2752Judge.lean:123`, `:138`, layer 0): cutoff
`K_HIT_144 * carryT 0 * nHtx 0`, carry `= t`, and `Screened (unrank (layer 0) (hWotsX a % nHtx 0))`. Target side:
`gate 0 t screenedRanks`, `offer 4 t = gate 0 t (range (NX 0))`, which read `Alt131.NX 0`, `Alt131.CT 0`, `Alt131.KH` and
`v.toNat % 2 ^ 144`. The four closed equalities, each proved here from lemmas on main:
* `Alt131.NX 0 = nHtx 0`: `Family.sizes` (`N_HTX 0 = Alt131.NX 0`) and `JudgeAnswer.N_HTX_eq_nHtx`;
* `Alt131.CT 0 = carryT 0`: `Family.sizes` (`htCarryT 0 = Alt131.CT 0`) and `JudgeAnswer.htCarryT_eq_carryT`;
* `Alt131.KH = K_HIT_144`: `decide` (as in `ok_iff`);
* `hWotsX a = a.toNat % 2 ^ 144`: `Bud.hWotsX_eq`.
The screened rank set is what `gate` / `offer` test: `x % nHtx 0 ∈ screenedRanks` is `x % nHtx 0 < nHtx 0 ∧ Screened ..`,
and `x % nHtx 0 < nHtx 0` holds because `nHtx 0 > 0` (`0 < Alt131.NX 0`, decided). No obstruction.

Hypotheses: none. Joint satisfiability: nothing is assumed; the statements are theorems about definitions of main. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External.Experiment Alias29.SearchCost
open Alias29.Images
noncomputable section
open OracleComp OracleSpec FieldTree FieldTree.Sr FieldTree.Sr.Signer
open scoped Classical

theorem layer_four : layer 4 = 0 := by decide

theorem nx_zero : Alt131.NX 0 = Uniform2752.SignerTables.nHtx 0 :=
  ((sizes 0 (by norm_num)).1).symm.trans (Uniform2752.JudgeAnswer.N_HTX_eq_nHtx (by norm_num))

theorem ct_zero : Alt131.CT 0 = Uniform2752.SignerTables.carryT 0 :=
  ((sizes 0 (by norm_num)).2.1).symm.trans (Uniform2752.JudgeAnswer.htCarryT_eq_carryT (by norm_num))

theorem kh_eq : Alt131.KH = K_HIT_144 := by decide

theorem nhtx_zero_pos : 0 < Uniform2752.SignerTables.nHtx 0 := by
  rw [← nx_zero]
  decide

theorem ok_iff_screened (t : ℕ) (v : Alias29.Shortage.Ans) :
    (Uniform2752.JudgeAll.judgeAll 0 t).ok v = true ↔ gate (layer 4) t screenedRanks v = true := by
  have J := Uniform2752.JudgeAll.judgeAll_ok_iff (l := 0) (by norm_num) t v
  rw [J]
  simp only [gate, allowed, layer_four, nx_zero, ct_zero, kh_eq, ← Bud.hWotsX_eq,
    decide_eq_true_eq, screenedRanks, Finset.mem_filter, Finset.mem_range]
  have hm : hWotsX v % Uniform2752.SignerTables.nHtx 0 < Uniform2752.SignerTables.nHtx 0 :=
    Nat.mod_lt _ nhtx_zero_pos
  tauto

theorem refused_iff_screened (t : ℕ) (v : Alias29.Shortage.Ans) :
    (Uniform2752.JudgeAll.judgeAll 0 t).bad v = true ↔
      offer 4 t v = true ∧ gate (layer 4) t screenedRanks v ≠ true := by
  have J := Uniform2752.JudgeAll.judgeAll_bad_iff (l := 0) (by norm_num) t v
  rw [J]
  simp only [offer, gate, allowed, layer_four, nx_zero, ct_zero, kh_eq, ← Bud.hWotsX_eq, ne_eq,
    decide_eq_true_eq, screenedRanks, Finset.mem_filter, Finset.mem_range]
  have hm : hWotsX v % Uniform2752.SignerTables.nHtx 0 < Uniform2752.SignerTables.nHtx 0 :=
    Nat.mod_lt _ nhtx_zero_pos
  tauto

/-- The hypothesis structure of `owner_none_covered_screened`, proved. -/
theorem screenedLink (t : ℕ) : ScreenedLink t := ⟨ok_iff_screened t, refused_iff_screened t⟩

/-- `owner_none_covered_screened` with no `ScreenedLink` hypothesis. -/
theorem owner_none_covered_screened_free (h : Hash) (c : Ctx) (t : ℕ)
    (miss : evalWithAnswerFn h (fullUP c (Uniform2752.JudgeAll.judgeAll 0 t) (ftsShape 4) (limit 4)) = none) :
    failSpaceRaw 4 t screenedRanks (shp (ftsShape 4)) (orcT h c (ftsShape 4) (limit 4) 0) :=
  owner_none_covered_screened h c t (screenedLink t) miss

#print axioms nx_zero
#print axioms ct_zero
#print axioms ok_iff_screened
#print axioms refused_iff_screened
#print axioms owner_none_covered_screened_free
end
end Alias29.Shortage.Keys.Family

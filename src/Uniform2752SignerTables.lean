import Uniform2752ScreenCensus
import Alias29JointWord

/-! Statement and proofs; built by the lead before landing. Statement-only module: the 2,752 signer's per-layer tables,
read from the census rows `Uniform2752.CountScreen.data` / `layer`
(Uniform2752ScreenCensus.lean), each with a lemma tying it to the row it comes from.

Census rows (layer 0..3): sums 435/396/434/397; carries 54398/55563/55713/55304; widths 54, 43, 54,
43 with the first (cut) digit of layer 3 of width 42 (`Uniform2752.CountScreen.geometry`); NX from
`newNX` (not restated: `nHtx` reads it from the row, no big literal appears here).

Old definitions that still hard-code the old values and are NOT edited here (file:line on origin/main).
Old values: sums 435/396/435/396, N_HTX 435-based at layers 2, 3, carries 54398/55563/54398/55563
(`l % 2` rule), first-digit width 43 at layer 3 (uniform `htW`), offers 722181/898520/1064219/1328199.

Wrong at layers 2, 3 (sum):
* Alias29DpMath.lean:53   `Alias29.Images.Dp.htV`  (`if l%2=0 then 435 else 396`; row: 434, 397)
* Alias29DpMath.lean:122-123 `layer_facts` (htV l = 435 or 396 for all l < 4)
Wrong at layers 2, 3 (NX; layers 0, 1 agree):
* Alias29JointWord.lean:15 `Alias29.Images.FieldTree.Sr.N_HTX` (layers 2, 3 repeat 0, 1)
* Alias29JointWord.lean:16 `htBarrettM` (2^175 / N_HTX l)
Wrong at layers 2, 3 (carry):
* Alias29PreBlocks.lean:19 `Alias29.Images.FieldTree.Pre.htCarryT` (`l%2` rule; rows 55713, 55304)
Wrong at layer 3 (first digit width; 43 instead of 42), layer sums through it:
* Alias29DpMath.lean:52 `htW` (uniform 54/43) and Alias29TreeFold.lean:16 `htW`
* Alias29JointWord.lean:55-58 `unrankWots`, `WotsOK` (htW l bound on every digit, htV l sum)
* Alias29JointWord.lean:59 `startsOf` (`v.count (htW l - 1)`, so 42 is not counted at layer 3)
Wrong rows (offers / carry / sum at layers 2, 3):
* Alias29JointWord.lean:19 `roWords` literals: layer 2 `435, 54398, 1064219`, layer 3
  `396, 55563, 1328199` (row: 434/55713/1090041, 397/55304/1328199); consumed by `MetaAt` (:20)
Hard-coded tables / literals elsewhere:
* Alias29StartTables.lean:11 `tables` (`DpInMem s 65536 43 396`, `DpInMem s 163840 54 435`) and :21
  `tables_run` (`dpCall s 4272 65536 43 396`); layer 3 needs sum 397 and one width-42 digit
* Alias29StartMarks.lean:31 (`dpCall t 4272 65536 43 396`)
* Alias29Cycles.lean:97 (`435+396+435+396`), Alias29Wire.lean:29 (54398, 55563 for layers 0, 1 only)
* Alias29PreInput.lean:34, Alias29PreWork.lean:28,97,107,125 (`htCarryT 0`/54398, layer 0 only: ok)
Consumers of the above (loop): `htV`: Alias29ColumnFamilyBounds.lean:104-105, Ranks.lean:93-115,
Alias29DpRows.lean:178-184, Alias29JointBijection.lean:180-187, Alias29JointRows.lean:109;
`N_HTX`: Alias29ColumnFamilyCheck.lean:13-31, Alias29JointBijection.lean:180-192,
Alias29JointRows.lean:109, Alias29JointWord.lean:81 (`drawRank`: `x < K_HIT_144 * htCarryT l *
N_HTX l`, rank `x % N_HTX l`, carry `x / N_HTX l % htCarryT l`), Uniform2752SearchLink.lean:21,58,
Uniform2752ScreenedJudge.lean, Uniform2752DrawDiv.lean; `htCarryT`: Alias29ColumnFamilyBounds/
Ranks/Words/Check, Alias29JointBijection/Rows/Word. -/

set_option autoImplicit false

namespace Uniform2752.SignerTables

/-- Signer digit sums, as read from the census rows: 435, 396, 434, 397. -/
def htV : ℕ → ℕ
  | 0 => 435
  | 1 => 396
  | 2 => 434
  | _ => 397

/-- Carry moduli: 54398, 55563, 55713, 55304. -/
def carryT : ℕ → ℕ
  | 0 => 54398
  | 1 => 55563
  | 2 => 55713
  | _ => 55304

/-- The signer's word count: read from the census row (`newNX`), no literal restated. -/
def nHtx (l : ℕ) : ℕ := Uniform2752.CountScreen.newNX l

/-- Offer counts read from the census row. -/
def offers (l : ℕ) : ℕ := (Uniform2752.CountScreen.data l).offers

/-- Width of the digit at position `i`: 54 at even layers, 43 at odd ones, 42 for the first digit
of layer 3. -/
def width (l i : ℕ) : ℕ := if l % 2 = 0 then 54 else if l = 3 ∧ i = 0 then 42 else 43

/-- Width of the first digit: 54, 43, 54, 42. -/
def firstWidth (l : ℕ) : ℕ := if l = 3 then 42 else if l % 2 = 0 then 54 else 43

theorem htV_eq_newV {l : ℕ} (hl : l < 4) : htV l = Uniform2752.CountScreen.newV l := by
  interval_cases l <;> rfl

/-- The census row's target is the signer sum. -/
theorem layer_target {l : ℕ} (hl : l < 4) : (Uniform2752.CountScreen.layer l).target = htV l :=
  (rfl : (Uniform2752.CountScreen.layer l).target = Uniform2752.CountScreen.newV l).trans
    (htV_eq_newV hl).symm

theorem htV_eq_data {l : ℕ} (hl : l < 4) : htV l = (Uniform2752.CountScreen.data l).target :=
  htV_eq_newV hl

/-- The four sums, as `Uniform2752.CountScreen.geometry` pins them. -/
theorem htV_list : [htV 0, htV 1, htV 2, htV 3] = [435, 396, 434, 397] := rfl

theorem carryT_eq_newCT {l : ℕ} (hl : l < 4) : carryT l = Uniform2752.CountScreen.newCT l := by
  interval_cases l <;> rfl

theorem carryT_eq_data {l : ℕ} (hl : l < 4) : carryT l = (Uniform2752.CountScreen.data l).carries :=
  carryT_eq_newCT hl

theorem nHtx_eq_data (l : ℕ) : nHtx l = (Uniform2752.CountScreen.data l).nx := rfl

/-- `N_HTX` of the 2,752 signer is the number of words of the row. -/
theorem nHtx_card {l : ℕ} (hl : l < 4) : (Uniform2752.CountScreen.layer l).words.card = nHtx l :=
  (Uniform2752.CountScreen.counts hl).1

/-- The row is the checked census row. -/
theorem census_row {l : ℕ} (hl : l < 4) :
    Uniform2752.CountScreen.Census (Uniform2752.CountScreen.layer l)
      (Uniform2752.CountScreen.data l) :=
  Uniform2752.CountScreen.checked l hl

theorem offers_eq_data (l : ℕ) : offers l = (Uniform2752.CountScreen.data l).offers := rfl

/-- Every width of the census row is `width l i`. -/
theorem layer_widths {l : ℕ} (hl : l < 4) (i : Fin ((Uniform2752.CountScreen.layer l).plain + 9)) :
    (Uniform2752.CountScreen.layer l).widths i = width l i.val :=
  (Uniform2752.CountScreen.geometry).2.2 l hl i

theorem firstWidth_eq_width {l : ℕ} (hl : l < 4) : firstWidth l = width l 0 := by
  interval_cases l <;> decide

/-- The first digit of the census row has width `firstWidth l` (42 at layer 3). -/
theorem layer_first_width {l : ℕ} (hl : l < 4) (h : 0 < (Uniform2752.CountScreen.layer l).plain + 9) :
    (Uniform2752.CountScreen.layer l).widths ⟨0, h⟩ = firstWidth l :=
  (layer_widths hl ⟨0, h⟩).trans (firstWidth_eq_width hl).symm

/-- The old tables disagree with the rows exactly where the finding says: sums at layers 2, 3,
carries at layers 2, 3 and the first-digit width at layer 3. -/
theorem old_tables_differ :
    _root_.Alias29.Images.Dp.htV 2 ≠ htV 2 ∧ _root_.Alias29.Images.Dp.htV 3 ≠ htV 3 ∧
    _root_.Alias29.Images.FieldTree.Pre.htCarryT 2 ≠ carryT 2 ∧
    _root_.Alias29.Images.FieldTree.Pre.htCarryT 3 ≠ carryT 3 ∧
    _root_.Alias29.Images.Dp.htW 3 - 1 ≠ firstWidth 3 - 1 := by
  decide

/-- The old tables agree with the rows at layers 0, 1 (sum and carry). -/
theorem old_tables_agree_low :
    _root_.Alias29.Images.Dp.htV 0 = htV 0 ∧ _root_.Alias29.Images.Dp.htV 1 = htV 1 ∧
    _root_.Alias29.Images.FieldTree.Pre.htCarryT 0 = carryT 0 ∧
    _root_.Alias29.Images.FieldTree.Pre.htCarryT 1 = carryT 1 := by
  decide

#print axioms htV_eq_newV
#print axioms layer_target
#print axioms htV_eq_data
#print axioms htV_list
#print axioms carryT_eq_newCT
#print axioms carryT_eq_data
#print axioms nHtx_eq_data
#print axioms nHtx_card
#print axioms census_row
#print axioms offers_eq_data
#print axioms layer_widths
#print axioms firstWidth_eq_width
#print axioms layer_first_width
#print axioms old_tables_differ
#print axioms old_tables_agree_low
end Uniform2752.SignerTables

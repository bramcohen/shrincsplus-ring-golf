import Uniform2752OneSpecJudge
import Uniform2752Judge

/-! Statement and proofs; built by the lead before landing.

One offer against the judge of the 2,752 rows: `OneSpecAll` is `OneSpecJ` at `judgeAll U.y U.cr`, with the witness `witAll`.

* `witAll U t a`: the accepted answer `a` has left the digits of the word `unrank (layer U.y) (hWotsX a % nHtx U.y)` in memory at the
  place `WDigs` uses, `ADDR_WOTS_DIGS = 0x1260`, one word of 8 bytes per digit, for the 2,752 length of the layer, `plain + 9` digits
  (`List.ofFn` of the word read as a list).
* `OneSpecAll image uo hit fail := OneSpecJ image uo hit fail (fun U => judgeAll U.y U.cr) witAll`.

What machine code would have to compute for `OneSpecAll`, by `judgeAll_ok_iff` and `judgeAll_bad_iff` (Uniform2752Judge), for `U.y < 4`,
with `x = hWotsX a` (the low 144 bits of the answer) and `c = U.cr`:
1. the cutoff comparison `x < K_HIT_144 * carryT l * nHtx l` (`K_HIT_144 = 128070`);
2. the carry `x / nHtx l % carryT l`, compared with `c` (a division by `nHtx l`, a remainder by `carryT l`);
3. the rank `x % nHtx l` and its unranking to the digits of `unrank (layer l) (x % nHtx l)`;
4. the Screened test of that word: nine-chain cover, starts at most 2, and the cut digit at layer 3.
Accepted (`ok`): 1, 2 and Screened; the digits are then in memory (`witAll`), pc is `hit`. Refused (`bad`): 1, 2 and not Screened; pc is
`fail` when the refusal counter is 0, else return with the counter decreased by one. Neither: not 1 or not 2; return, counter unchanged.

What exists on main with a specification, and what does not:
* Unranking has a specification: `Alias29.U2752.SplitDecoder.run` (src/SplitDecoder.lean). Its hypotheses: `CodeAt im s.pc code`,
  `RankFront.Loaded s`, `s.getReg .x23 = BitVec.ofNat 64 l.val` (the layer, `l : Fin 4`), `z.toNat < newNX l.val`, `x5 = RankProduct.lo (z.setWidth 128)`,
  `x6 = RankProduct.hi (z.setWidth 128)` (the rank `z`, 112 bits, as the two halves of the product form). Its result: `Steps` of `instructions l z`
  with `cycles l z ≤ allowance l`, pc advanced by 292 bytes, `RegsPreserved clobber`, a frame, and `digits t l = unrank (layer l.val) z.toNat` where
  `digits` reads `RankFront.output = 0x4000`, not `ADDR_WOTS_DIGS = 0x1260`: a copy of the digits (or a decoder that writes at 0x1260) is
  a further piece, and is not specified.
* Not specified: the cutoff comparison, the division by `nHtx` and the remainder by `carryT` (the rank handed to the decoder as `x5`, `x6`),
  the Screened test, and the glue between these pieces.
-/
set_option autoImplicit false
namespace Alias29.Images.FieldTree.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Pre (htCarryT)
open Pk (allClob)
open Startup ShrincsGolfCandidate.S2795.Wire
open Alias29.Images.FieldTree.Sr
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree Alias29.Images.Dp
open Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr.Z

set_option maxRecDepth 8000

/-- The digits of the unranked word of the answer are in memory where `WDigs` reads them (`ADDR_WOTS_DIGS`), `plain + 9` words. -/
def witAll (U : Up) (t : MachineState) (a : BitVec 256) : Prop :=
  WDigs t (List.ofFn (_root_.Uniform2752.CountScreen.unrank (_root_.Uniform2752.CountScreen.layer U.y)
    (hWotsX a % _root_.Uniform2752.SignerTables.nHtx U.y))) ((_root_.Uniform2752.CountScreen.layer U.y).plain + 9)

/-- **One offer** against the judge of the 2,752 rows. -/
def OneSpecAll (image : Image) (uo hit fail : Word) : Prop :=
  OneSpecJ image uo hit fail (fun U => _root_.Uniform2752.JudgeAll.judgeAll U.y U.cr) witAll

/-- The cutoff and the carry of an answer at layer `l` and target `c`. -/
def cutAll (l c : ℕ) (a : BitVec 256) : Prop :=
  hWotsX a < K_HIT_144 * _root_.Uniform2752.SignerTables.carryT l * _root_.Uniform2752.SignerTables.nHtx l ∧
    hWotsX a / _root_.Uniform2752.SignerTables.nHtx l % _root_.Uniform2752.SignerTables.carryT l = c

/-- The word of the answer is screened. -/
def screenedAll (l : ℕ) (a : BitVec 256) : Prop :=
  (_root_.Uniform2752.CountScreen.layer l).Screened
    (_root_.Uniform2752.CountScreen.unrank (_root_.Uniform2752.CountScreen.layer l)
      (hWotsX a % _root_.Uniform2752.SignerTables.nHtx l))

theorem judgeAll_ok_keys {l : ℕ} (hl : l < 4) (c : ℕ) (a : BitVec 256) :
    (_root_.Uniform2752.JudgeAll.judgeAll l c).ok a = true ↔ cutAll l c a ∧ screenedAll l a :=
  _root_.Uniform2752.JudgeAll.judgeAll_ok_iff hl c a

theorem judgeAll_bad_keys {l : ℕ} (hl : l < 4) (c : ℕ) (a : BitVec 256) :
    (_root_.Uniform2752.JudgeAll.judgeAll l c).bad a = true ↔ cutAll l c a ∧ ¬ screenedAll l a :=
  _root_.Uniform2752.JudgeAll.judgeAll_bad_iff hl c a

open Classical in
/-- The three outcomes of `OneSpecJ` at `judgeAll`, keyed to the cutoff, the carry and the Screened test. `P`: accepted, `Q`: refused,
`R`: neither. -/
theorem outcome_all {l : ℕ} (hl : l < 4) (c : ℕ) (a : BitVec 256) (P Q R : Prop) :
    (if (_root_.Uniform2752.JudgeAll.judgeAll l c).ok a = true then P
      else if (_root_.Uniform2752.JudgeAll.judgeAll l c).bad a = true then Q else R) ↔
    (if cutAll l c a ∧ screenedAll l a then P
      else if cutAll l c a ∧ ¬ screenedAll l a then Q else R) := by
  have h1 := judgeAll_ok_keys hl c a
  have h2 := judgeAll_bad_keys hl c a
  by_cases hok : (_root_.Uniform2752.JudgeAll.judgeAll l c).ok a = true
  · rw [if_pos hok, if_pos (h1.mp hok)]
  · rw [if_neg hok, if_neg (fun h => hok (h1.mpr h))]
    by_cases hbad : (_root_.Uniform2752.JudgeAll.judgeAll l c).bad a = true
    · rw [if_pos hbad, if_pos (h2.mp hbad)]
    · rw [if_neg hbad, if_neg (fun h => hbad (h2.mpr h))]

#print axioms judgeAll_ok_keys
#print axioms judgeAll_bad_keys
#print axioms outcome_all

end Alias29.Images.FieldTree.Sr.UO

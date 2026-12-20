import Uniform2754IncompleteEntryEval
import Uniform2754IncompleteTop32Data
import Uniform2754IncompleteSeedForm
import Mathlib.Tactic.Eval
/-!
The entry table of the cut-32 vector of the Incomplete suffix (judeallred-f1, CH40b).

`E32` bounds the stored cut-32 vector `IncompleteTop32Data.TP` read through the entry weights:
entry `(I, J)` is the sum over `k ≤ I` of the value at `(k, I - k, J)` with the divisor `k!`,
over `2^120`, rounded upward.  `e32_I` checks row `I` of `E32` against `TP` in integers (common
denominator `29! · 2^128`), and `z_ok` checks that the stored rows with `k + a ≥ 30` are zero.
-/
namespace Uniform2754.IncompleteEntry32Data

-- Synchronous elaboration: the memory of each kernel check is released before the next one starts.
set_option Elab.async false

open IncompleteLaw IncompleteWordCert IncompleteWordRows IncompleteWordRound IncompleteWordEval
  IncompleteTopEval IncompleteMaskData IncompleteEntryEval IncompleteTop32Data

/-- The numerator of entry `(I, J)` over `29! · 2^128`. -/
def e32Num (TP : List (List (List ℕ))) (I J : ℕ) : ℕ :=
  ((List.range 30).map fun k =>
    if k ≤ I then topNum TP k (I - k) J * (Nat.factorial 29 / k.factorial) else 0).sum

/-- Row `I` of the entry table against the stored vector. -/
def e32Chk (TP : List (List (List ℕ))) (E : List (List ℕ)) (I : ℕ) : Bool :=
  (List.range 30).all fun J =>
    decide (e32Num TP I J * 2 ^ 120 ≤ look E I J * (Nat.factorial 29 * 2 ^ 128))

/-- The stored rows beyond the capacity are zero. -/
def zChk (TP : List (List (List ℕ))) : Bool :=
  (List.range 3).all fun g => (List.range 30).all fun k => (List.range 30).all fun a =>
    decide (30 ≤ k + a → List.getD (List.getD (List.getD TP g []) k []) a 0 = 0)

/-- Generator of the entry table (used only through `eval%`). -/
def e32Gen (TP : List (List (List ℕ))) : List (List ℕ) :=
  (List.range 30).map fun I => (List.range 30).map fun J =>
    (e32Num TP I J * 2 ^ 120 + (Nat.factorial 29 * 2 ^ 128 - 1)) / (Nat.factorial 29 * 2 ^ 128)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
noncomputable def E32 : List (List ℕ) := eval% (
  let Wr := wrGenAll spec32 (2 ^ 560) 112
    (combineAll (allBlocksA spec32 (2 ^ 560) 29 rows32 158) (allBlocksB spec32 (2 ^ 560) 29 rows32 158))
  let TP := [topGenG 8 0 5 Vs (genAll 32 3 false).2 (genAll 32 3 true).2 Wr,
   topGenG 8 6 12 Vs (genAll 32 8 false).2 (genAll 32 8 true).2 Wr,
   topGenG 8 13 29 Vs (genAll 32 15 false).2 (genAll 32 15 true).2 Wr]
  e32Gen TP)

set_option maxRecDepth 100000 in
theorem z_ok : zChk TP = true := by decide +kernel

kernel_family e32 30 (fun I => e32Chk TP E32 I = true)

#print axioms z_ok
#print axioms e32_all

end Uniform2754.IncompleteEntry32Data

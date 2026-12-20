import Uniform2754IncompleteSeedC1
import Uniform2754IncompleteSeedC2
import Uniform2754IncompleteSeedC3
import Uniform2754IncompleteSeedC4
import Uniform2754IncompleteSeedC5
import Alias29EndFull
import Alias29PinAllWays
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
/-!
The seed of the Incomplete suffix fold is the terminal table of the alias pin chain
(judeallred-f1, CH40b).

`seed_terminal`: for `k + h ≤ 28`, `IncompleteSeedForm.virt k h = table8 k h / h!`, where `table8`
is `Alias29PinAllTable.table8`, the cut-36 terminal table that the chain bounds the end quote by
(`applyTable8`, `endBridge`).  The right-hand side is, by definition,
`Uniform2754.ChainScalarProof.physical k h` (`Uniform2754ChainScalarProofPhysicalEnd`).  This is the
link `SeedIsTerminal` named in `IncompleteClosed29`, for `k + h ≤ 28`.

Proof.  `Alias29PinAllWays.fullEq8` gives `full book8 k h = fullDen8 k h * table8 k h` and
`Alias29EndFull.resultEq8` reads `full book8 k h` from the stored numerators `result8 k h`.  The
kernel checks `nk_k` compare those with the numerators of the closed form, entry by entry (they are
equal, and not negative), and `virtDen k h = fullDen8 k h * h!`.

The diagonal `k + h = 29`.  The stored numerators stop at `k + h = 28`, so the thirty values
`virt k h` with `k + h = 29` are not linked here; `SeedVirtual29` is the name of that link
(`virt k h = table8 k h / h!` there as well).  On the side of `table8`, every place I found where
the chain discharges the cap `∀ k h, k + h ≤ n → table8 k h ≤ T k h` with stored numbers has
`n ≤ 28` (the ordinary chain, `Fintype.card H ≤ 28`); `HighLoadCarrierRolled.rolledPay` and
`ChainScalarProof.physical` hold for all `k h` without reading stored values.  The Incomplete fold
does read `virt` on that diagonal (its seed vector has `k + h ≤ 29`, the extra label being the
virtual center), so the link stays named.

`IncompleteProcessFold` (named, not proved, not started): the exact statement would be that the
value of the Incomplete suffix process entering cut 28 with entry weights `w` is at most
`entry 29 w (foldVal (fun b => kernel (blocks b)) [32, 28] (seed virt))` for the law blocks
`blocks 32`, `blocks 28` on the groups read from `IncompleteCap.cap`.  No Lean statement in this
tree bounds that process by the fold; `IncompleteClosed29.entry28_closed` bounds the fold only.

This module imports `Alias29EndFull`, so it can be checked only in a tree that has the generated
tables.
-/
namespace Uniform2754.IncompleteSeedLink

-- Synchronous elaboration: the memory of each kernel check is released before the next one starts.
set_option Elab.async false

open IncompleteSeedForm IncompleteSeedData IncompleteSeedC1 IncompleteSeedC2 IncompleteSeedC3
  IncompleteSeedC4

/-- Row `k`: the numerators of the closed form equal the given ones and are not negative. -/
def linkChk (AYT : List (List (List ℕ))) (res : ℕ → ℕ → ℤ) (k : ℕ) : Bool :=
  (List.range (29 - k)).all fun h =>
    decide (resZ (acT AYT) k h = res k h) && decide (0 ≤ resZ (acT AYT) k h)

kernel_family nk 29 (fun k => linkChk AYT _root_.Alias29.FastEnd.result8 k = true)

theorem den_eq (k h : ℕ) :
    ((virtDen k h : ℕ) : ℚ)
      = Short2755.Primary.RootGame.Alias29.Reentry.Partial.fullDen8 k h * (h.factorial : ℚ) := by
  unfold virtDen Dd Short2755.Primary.RootGame.Alias29.Reentry.Partial.fullDen8
    Short2755.Primary.RootGame.Alias29.Reentry.Partial.priceDen4
  push_cast
  ring

/-- **The seed is the terminal table**, for at most 28 labels. -/
theorem seed_terminal (k h : ℕ) (hkh : k + h ≤ 28) :
    ((virt k h : ℚ≥0) : ℚ)
      = Short2755.Primary.RootGame.Alias29.Reentry.Partial.table8 k h / (h.factorial : ℚ) := by
  have h1 : linkChk AYT _root_.Alias29.FastEnd.result8 k = true := nk_all k (by omega)
  unfold linkChk at h1
  rw [List.all_eq_true] at h1
  have h2 := h1 h (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨e, nn⟩ := h2
  rw [← acS_eq LW CT AT PT QT PY PY1 QY QY1 AYT law_ok cdfc_all atm_all pk_all qk_all pyk_all qyk_all
    ak_all] at e nn
  have hf := Short2755.Primary.RootGame.Alias29.Reentry.Partial.fullEq8 _root_.Alias29.FastEnd.book8
    _root_.Alias29.FastEnd.bookOk k h
  rw [← _root_.Alias29.FastEnd.resultEq8 k h, ← e] at hf
  have hn : ((virtNum k h : ℕ) : ℚ) = ((resZ acS k h : ℤ) : ℚ) := by
    unfold virtNum virtNumOf
    exact_mod_cast congrArg (Int.cast : ℤ → ℚ) (Int.toNat_of_nonneg nn)
  have hD := den_eq k h
  have hfac : (h.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h)
  have hden : Short2755.Primary.RootGame.Alias29.Reentry.Partial.fullDen8 k h ≠ 0 := by
    unfold Short2755.Primary.RootGame.Alias29.Reentry.Partial.fullDen8
      Short2755.Primary.RootGame.Alias29.Reentry.Partial.priceDen4
    positivity
  unfold virt
  rw [NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast, hn, hD, hf]
  field_simp

#print axioms seed_terminal

end Uniform2754.IncompleteSeedLink

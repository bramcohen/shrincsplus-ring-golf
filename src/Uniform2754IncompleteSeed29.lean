import Uniform2754IncompleteSeedC1
import Uniform2754IncompleteSeedC2
import Uniform2754IncompleteSeedC3
import Uniform2754IncompleteSeedC4
import Uniform2754IncompleteSeedC5
import Uniform2754IncompleteEntry28
/-!
The seed bound of the Incomplete suffix fold, proved (judeallred-f1, CH40b).

`IncompleteSeedForm.virt` is the seed as a closed form: the stage-by-stage transcription of
`alias29_exact8.py` at `N = 29`, whose output is `alias29_virtual.csv`.  `hv` is the bound that the
suffix theorems took as a named input, for that closed form:

  `virt i h · h! ≤ Vs[i][h] · 2^(11 h) / 2^200` whenever `i + h ≤ 29`,

by the kernel checks of `IncompleteSeedC1` to `IncompleteSeedC5`.  `reach32_virt` and `entry28_virt` are
`IncompleteTop32.reach32` and `IncompleteEntry28.entry28_le` with that input closed.

**Named inputs left.**
* `capf` with `IncompleteSlotRoots.CapOk capf`: the capacity table where the slot roots read it.
* Not a hypothesis of these theorems, but an obligation of whoever uses them: that the terminal
  value of the fold is at most `virt` (the closed form is the script's; no statement here links it
  to the process it prices), and that the fifteen fees `IncompleteSeedForm.invoice` are those of
  `Alias29PinAllInvoice.invoice` (they are restated, not imported).
-/
namespace Uniform2754.IncompleteSeed29

open Finset BlockFold IncompleteBlockFold IncompleteSlots IncompleteWordEval IncompleteTopEval IncompleteLaw
  IncompleteSeedForm IncompleteSeedData IncompleteSeedC1 IncompleteSeedC2 IncompleteSeedC3
  IncompleteSeedC4 IncompleteSeedC5 IncompleteTop32 IncompleteTop32Data IncompleteEntry28
  IncompleteEntry28Data

/-- **The seed bound.** -/
theorem hv (i h : ℕ) (hih : i + h ≤ 29) :
    virt i h * (h.factorial : ℚ≥0) ≤ (look Vs i h : ℚ≥0) * 2 ^ (11 * h) / 2 ^ FV :=
  hv_of LW CT AT PT QT PY PY1 QY QY1 AYT law_ok cdfc_all atm_all pk_all qk_all pyk_all qyk_all ak_all Vs hk_all i h hih

section Closed

variable (capf : ℕ → ℕ → ℕ → ℕ) (hc : IncompleteSlotRoots.CapOk capf)

include hc in
/-- **The cut-32 step from the closed-form seed.** -/
theorem reach32_virt (blocks : ℕ → Block) (h32 : blocks 32 = block32 29 (groups capf 32 28 29)) :
    Reach (fun b => kernel (blocks b)) [32] (seed virt) Top32 :=
  reach32 capf hc virt hv blocks h32

include hc in
/-- **The entry of the two-block fold from the closed-form seed.** -/
theorem entry28_virt (blocks : ℕ → Block) (h32 : blocks 32 = block32 29 (groups capf 32 28 29))
    (h28 : blocks 28 = block28 29 (groups capf 28 28 29)) (w : ℕ → ℕ → ℚ≥0) :
    entry 29 w (foldVal (fun b => kernel (blocks b)) [32, 28] (seed virt))
      ≤ ∑ I ∈ range 30, ∑ J ∈ range 30, w I J * ((look E28 I J : ℚ≥0) / 2 ^ 120) :=
  entry28_le capf hc virt hv blocks h32 h28 w

end Closed

#print axioms hv
#print axioms reach32_virt
#print axioms entry28_virt

end Uniform2754.IncompleteSeed29

import SignLogHeapRuleTip2752
import SignLogHeapRuleResume2752

/-!
The `Rules` of `SignLogHeapTraverse2752` assembled from the phase rules proven so far
(`tip_step`, `row_step`, `resume_step`), and the run of one search under them (`search_run'`).

Named hypotheses:
* ledger preservation, one per booked transition: `seekInv`, `descendInv`, `matchInv`,
  `appendInv`, `missInv` (as in `Rules`), `tipInv` (a tip), `rowAdv`/`rowHit` (a row below the root),
  `resAdv`/`resHit` (a resume whose parent is below the root);
* `rootRow`: the `row` rule at the root (`H.active = 1`), and `rootResume`: the `resume` rule
  into the root row (`H.active < 4`). Both run through the indexed scan helper (`scan_root`,
  then `pair44` or `adv51` of `SignLogSeekRootRows2752`) and are not yet proven.

Satisfiability: with `Inv` always true and `Offer` always true, the ledger hypotheses hold, and
`rootRow`, `rootResume` hold by sending the configuration to `stopped` at the same heap with the
empty prefix. That satisfies `Step`, since `Real` is `Offer` there and the weight drops.
-/

namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false

variable {l : Layer} {I : Inputs} {h : Hash} {Offer : Heap → MachineState → Prop}
  {Inv : Heap → Ledger → Prop}

theorem rules_of
    (seekInv : ∀ H L, Inv H L → Inv H (L.add head))
    (descendInv : ∀ H L, Inv H L → Inv H.descend (L.add head))
    (matchInv : ∀ H L li ri v tw, Inv H L →
      Inv (H.matched l li ri v tw) (L.add (body (7 * H.top.recs.length))))
    (appendInv : ∀ H L li ri v, Inv H L →
      Inv (H.appended l li ri v) (L.add (body (10 * (tagIdx H.top (H.label l v)).length + 5))))
    (missInv : ∀ H L, Inv H L → Inv H (L.add (loopsOnly 2616)))
    (tipInv : ∀ H L v tw, Inv H L → Inv (H.tipped l v tw) (L.add (body (7 * H.top.recs.length))))
    (rowAdv : ∀ H L, Inv H L → Inv H.advanced (L.add (rowBook (H.rowEnd - H.curIdx l))))
    (rowHit : ∀ H L i, Inv H L → i < H.rowEnd - H.curIdx l →
      Inv (H.cursored ((recAddr l H.other (H.curIdx l + i + 1)).truncate 32)) (L.add (rowBook (i + 1))))
    (resAdv : ∀ H L, Inv H L → Inv H.popped.advanced (L.add (rowBook H.popped.rowEnd)))
    (resHit : ∀ H L i, Inv H L → i < H.popped.rowEnd →
      Inv (H.popped.cursored ((recAddr l H.popped.other (i + 1)).truncate 32)) (L.add (rowBook (i + 1))))
    (rootRow : ∀ H L s, Real l I Offer Inv ⟨H,.row,L⟩ s → H.active = 1 →
      Step l I h Offer Inv ⟨H,.row,L⟩ s)
    (rootResume : ∀ H L n s, Real l I Offer Inv ⟨H,.resume n,L⟩ s → H.active < 4 →
      Step l I h Offer Inv ⟨H,.resume n,L⟩ s) :
    Rules l I h Offer Inv where
  tip := fun _ _ _ re => tip_step tipInv re
  row := fun H L s re => by
    by_cases d : 2 ≤ H.active
    · exact row_step rowAdv rowHit re d
    · have a1 : 1 ≤ H.active := re.1.1.active.1
      exact rootRow H L s re (by omega)
  resume := fun H L n s re => by
    by_cases d : 4 ≤ H.active
    · exact resume_step resAdv resHit re d
    · exact rootResume H L n s re (by omega)
  seekInv := seekInv
  descendInv := descendInv
  matchInv := matchInv
  appendInv := appendInv
  missInv := missInv

end Alias29.U2752.LogHeap.Logical.Traverse

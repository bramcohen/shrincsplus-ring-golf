import SignLogHeapRuleTip2752
import SignLogHeapRootRow2752

/-!
The `Rules` of `SignLogHeapTraverse2752` assembled from the phase rules: `tip_step`, `row_step`
and `root_row_step` (by `H.active ≥ 2` or `= 1`), `resume_step` and `root_resume_step` (by
`H.active ≥ 4` or `< 4`).

Named hypotheses:
* ledger preservation, one per booked transition: `seekInv`, `descendInv`, `matchInv`,
  `appendInv`, `missInv` (as in `Rules`), `tipInv` (a tip), `rowAdv`/`rowHit` (a row below the root),
  `resAdv`/`resHit` (a resume whose parent is below the root);
* `rootAdv`/`rootHit` (a root row), `rootResAdv`/`rootResHit` (a resume into the root row): the
  invariant after the root row's advance or hit, booked as `rowBook 0`;
* `offer`: `Offer` accepts every `RootHit` state (the root pair at the matched word).

Satisfiability: all of them hold with `Inv` and `Offer` always true.

`search`: `search_run` under `rules_of` with `Offer := RootHit`, so `offer` is the identity and
only the ledger hypotheses remain: one search from a seek reaches Miss or a root hit, and its steps
fit the ledger.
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
    (missInv : ∀ H L, Inv H L → Inv H (L.add (loopsOnly 2627)))
    (tipInv : ∀ H L v tw, Inv H L → Inv (H.tipped l v tw) (L.add (body (7 * H.top.recs.length))))
    (rowAdv : ∀ H L, Inv H L → Inv H.advanced (L.add (rowBook (H.rowEnd - H.curIdx l))))
    (rowHit : ∀ H L i, Inv H L → i < H.rowEnd - H.curIdx l →
      Inv (H.cursored ((recAddr l H.other (H.curIdx l + i + 1)).truncate 32)) (L.add (rowBook (i + 1))))
    (resAdv : ∀ H L, Inv H L → Inv H.popped.advanced (L.add (rowBook H.popped.rowEnd)))
    (resHit : ∀ H L i, Inv H L → i < H.popped.rowEnd →
      Inv (H.popped.cursored ((recAddr l H.popped.other (i + 1)).truncate 32)) (L.add (rowBook (i + 1))))
    (rootAdv : ∀ H L, Inv H L → Inv H.advanced (L.add (rowBook 0)))
    (rootHit : ∀ H L cu, Inv H L → Inv (H.cursored cu) (L.add (rowBook 0)))
    (rootResAdv : ∀ H L, Inv H L → Inv H.popped.advanced (L.add (rowBook 0)))
    (rootResHit : ∀ H L cu, Inv H L → Inv (H.popped.cursored cu) (L.add (rowBook 0)))
    (offer : ∀ H t, RootHit l I H t → Offer H t) :
    Rules l I h Offer Inv where
  tip := fun _ _ _ re => tip_step tipInv re
  row := fun H L s re => by
    by_cases d : 2 ≤ H.active
    · exact row_step rowAdv rowHit re d
    · have a1 : 1 ≤ H.active := re.1.1.active.1
      exact root_row_step rootAdv rootHit offer re (by omega)
  resume := fun H L n s re => by
    by_cases d : 4 ≤ H.active
    · exact resume_step resAdv resHit re d
    · exact root_resume_step rootResAdv rootResHit offer re (by omega)
  seekInv := seekInv
  descendInv := descendInv
  matchInv := matchInv
  appendInv := appendInv
  missInv := missInv

/-- One search from a seek, with the root hit as the offer: it ends at Miss or at a `RootHit`,
within the ledger. -/
theorem search
    (seekInv : ∀ H L, Inv H L → Inv H (L.add head))
    (descendInv : ∀ H L, Inv H L → Inv H.descend (L.add head))
    (matchInv : ∀ H L li ri v tw, Inv H L →
      Inv (H.matched l li ri v tw) (L.add (body (7 * H.top.recs.length))))
    (appendInv : ∀ H L li ri v, Inv H L →
      Inv (H.appended l li ri v) (L.add (body (10 * (tagIdx H.top (H.label l v)).length + 5))))
    (missInv : ∀ H L, Inv H L → Inv H (L.add (loopsOnly 2627)))
    (tipInv : ∀ H L v tw, Inv H L → Inv (H.tipped l v tw) (L.add (body (7 * H.top.recs.length))))
    (rowAdv : ∀ H L, Inv H L → Inv H.advanced (L.add (rowBook (H.rowEnd - H.curIdx l))))
    (rowHit : ∀ H L i, Inv H L → i < H.rowEnd - H.curIdx l →
      Inv (H.cursored ((recAddr l H.other (H.curIdx l + i + 1)).truncate 32)) (L.add (rowBook (i + 1))))
    (resAdv : ∀ H L, Inv H L → Inv H.popped.advanced (L.add (rowBook H.popped.rowEnd)))
    (resHit : ∀ H L i, Inv H L → i < H.popped.rowEnd →
      Inv (H.popped.cursored ((recAddr l H.popped.other (i + 1)).truncate 32)) (L.add (rowBook (i + 1))))
    (rootAdv : ∀ H L, Inv H L → Inv H.advanced (L.add (rowBook 0)))
    (rootHit : ∀ H L cu, Inv H L → Inv (H.cursored cu) (L.add (rowBook 0)))
    (rootResAdv : ∀ H L, Inv H L → Inv H.popped.advanced (L.add (rowBook 0)))
    (rootResHit : ∀ H L cu, Inv H L → Inv (H.popped.cursored cu) (L.add (rowBook 0)))
    {H : Heap} {L : Ledger} {s : MachineState}
    (at0 : AtSeek l I H s) (inv : Inv H L) (sh : Shape l H none) :
    ∃ H' L' t k qs, Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k qs ∧
      ((Realizes l I H' t ∧ t.pc = LogHeads.missPC l) ∨ RootHit l I H' t) ∧ Inv H' L' ∧
      k + L.steps ≤ L'.steps :=
  search_run (Offer := RootHit l I) (rules_of seekInv descendInv matchInv appendInv missInv tipInv
    rowAdv rowHit resAdv resHit rootAdv rootHit rootResAdv rootResHit (fun _ _ x => x)) at0 inv sh

end Alias29.U2752.LogHeap.Logical.Traverse

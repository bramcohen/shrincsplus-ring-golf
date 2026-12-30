import SignLogCapFixedContents2752
import SignLogCapOwnerFrame2752

/-! See docs/reduction/SignLogCapOwnerRest2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree Entry Snapshot Outside)
open Signer.Scan.Stores.OwnerOffer.Callback (Done Away)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Append (Chain pointer)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {s u t : MachineState} {l : Tree} {p : Place} {c : Fin (newCT 0)}
    {ps : List Word} {q d : Word} {x y : RowLabel} {xs : List RowLabel} {b : Bool}
    {reply : BitVec 256}

private theorem high_mem (done : Done l u t reply) (w : Word) (hi : 0x100070 ≤ w.toNat) :
    t.getMem w = u.getMem w := by
  apply done.frame
  · unfold Away Outside
    refine ⟨by omega,by omega,by omega,?_⟩
    rintro rfl
    exact absurd hi (by decide)
  · rintro rfl
    exact absurd hi (by decide)

theorem Routed.after_owner (go : Routed (.owner l) s u b y x ps d xs)
    (f : OwnerFrame l p c s ps) (done : Done l u t reply) :
    ∃ q qs, ps = q::qs ∧ Scan.saved t = q+28 ∧ Scan.selected t = q+28 ∧
      Contents t (Scan.selected t) qs d xs := by
  refine go.after_call (n := 0x100070) ?_ (high_mem done)
    (congrArg Snapshot.node done.snapshot) ?_
  · intro w hw
    have e := f.others w hw
    unfold Entry at e
    unfold Room
    constructor <;> omega
  · apply high_mem done
    unfold Scan.cur
    rw [f.node]
    decide

end Alias29.U2752.LogHeads.Bucket.Site

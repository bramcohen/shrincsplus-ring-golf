import SignLogA5ReachDeep2752

/-! Fresh and suspended rows both start below the root (1 < j).
See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height Lazy)
open Stores.Owner.Heap (endAt limitAt)
open Cache (Slot)
open Reserve (rank suffix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

def OnTip (x : Paid) (h : Height) (a : MachineState) : Prop :=
  ∀ {A c : ℕ → ℕ} {L : Finset (Slot h)} {s j},
    Seeking x A c L s s j → Held a a s s → frame x s → h.count ≤ j →
    endAt s j < limitAt s j → minimal x h a s c (rank A c L s j)

theorem remaining {x : Paid} {h : Height} {a : MachineState}
    (back : OnResume x h a) (tip : OnTip x h a) (hit : OnMatch x h a) : Remaining x h a := by
  refine ⟨back,tip,?_,?_⟩
  · intro A c L s j n k node held fr deep hi room draw seen paused
    have f := node.both
    have openAt := (f.openAt node.lo node.hi (.inr room)).1
    obtain ⟨row,ptr⟩ := paused.restore f.ok.book.left f.left node.lo hi draw seen
    obtain ⟨result,plan⟩ := Deep.choose s j n k
    obtain ⟨u,run,out⟩ := Deep.suspended row deep node.pc node.ptr openAt ptr plan
    have cut : Scanning x A c L s s j n k (rank A c L s j) :=
      ⟨f,deep,hi,room,draw,node.spine,node.rest.skip j,row,row,
        Reserve.pausedBalance f.ok.book.left deep hi draw seen paused L⟩
    exact scan (M := Lazy.tests j+22) cut held fr hit (by unfold Lazy.tests; split <;> omega)
      (by omega) run out
  · intro A c L s j n row held fr
    obtain ⟨result,plan⟩ := Deep.choose s j n 0
    have l := row.left
    obtain ⟨u,run,out⟩ := Deep.fresh l.row row.deep l.pc l.child l.link plan
    have cut : Scanning x A c L s s j n 0 (rank A c L s j + suffix n 0) :=
      ⟨row.both,row.deep,row.hi,row.room,row.draw,row.spine,row.rest,l.row,row.right.row,
        Reserve.freshBalance A c L n row.zero⟩
    exact scan (M := 19) cut held fr hit (by decide) (by decide) run out

#print axioms remaining
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical

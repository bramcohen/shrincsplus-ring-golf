import SignLogHeapFramedRuns2752
import SignLogHeapInitialPrice2752

/-!
`Fits l` for every layer, from the repriced work of `SignLogHeapInitialPrice2752`
(`initial_search_room`), so the offer loop from the stage entry reaches `Offers.ResultAt` at all
three layers.

* `fits_all`: `Fits l`. The root start installs in `rootSetup l ≤ setupCost l` cycles (it stops
  at the root seek, before the descent of `setupCost`), and `potential l H₀ = pot0 l`.
* `result_all`: `ResultAt h p l s` from `pc = resumePC l`, `Environment l s` and pad zero.

No named hypotheses.
-/

namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open LowerFrames (resumePC)
open Signer.Scan.Attached.Route.LowerCall (Environment)
open Uniform2752.Digest (Place)
open SignerLog.Scan.Offers (pad ResultAt)
set_option autoImplicit false

variable {l : Layer} {s : MachineState} {h : Hash} {p : Place}

theorem setup_le (l : Layer) : rootSetup l ≤ SignerLog.Scan.PathWindow.setupCost l := by
  unfold rootSetup SignerLog.Scan.PathWindow.setupCost
  omega

theorem fits_all (l : Layer) : Fits l := by
  have room := initial_search_room l
  have le := setup_le l
  rw [potential_zero] at room
  unfold Fits
  omega

theorem result_all (pc : s.pc = resumePC l) (env : Environment l s) (zero : pad s = 0) :
    ResultAt h p l s :=
  result (fits_all l) pc env zero

end Alias29.U2752.LogHeap.Logical.Traverse

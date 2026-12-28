import Uniform2752JoinEarlier
import Uniform2752JoinLowerLoop

/-! At full, the offer history is exactly the earlier rectangle
in the normalized physical address space of the two children. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base addr lists count count_le list_span capacity modulus Fields)
open TopBatch (w read small)
open Uniform2752.JoinHeap Uniform2752.JoinProducer
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (layer)
open Uniform2752.JoinRows (layout)
open Uniform2752.JoinClean (NoTwins scan)
open Uniform2752.Trees (Shape)
open JoinNode (Node Match)
open JoinRecover (Child)
open Signer.Scan.Attached.Route.LowerCall
open TopBatch.Next (Layout)
open Uniform2752.JoinReplay (Rules Runs)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

variable {l : Layer} {s : MachineState} {j : Nat}
variable {T : Tree} {f : Tree.Prepare} {q : Hash}
open Uniform2752.JoinReuse (Pair)
open Uniform2752.JoinStore (load refs)
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinClean (agree)

local instance historyEq : DecidableEq Body := Classical.typeDecidableEq _

def normalized (c : Child) := load c.value c.first c.batch
def vector (c : Child) := refs c.first c.batch

def rootTest (p : Plan) (l : Layer) :=
  Uniform2752.JoinRoot.test (normalized (p.child 2)) (normalized (p.child 3))
    (agree (modulus l 1))

def prior (p : Plan) (l : Layer) (r : Nat) :=
  Uniform2752.JoinOffers.earlier (rootTest p l) r

theorem Offers.prior_eq {p : Plan} {out : List Pair} (offers : Offers p l s out)
    (off : cursorAt s 1 = 0) (saved : AllSaved p l q s T f) (cov : Covered s l) :
    out = prior p l (stepAt s 1) := by
  have hi : 3 < count l := by cases l <;> decide
  have seen := cov 1 le_rfl hi
  rw [drawsAt,off,if_pos rfl,Nat.add_zero] at seen
  have dx := (saved 2 (by decide) (by omega)).state.expose.size
  have py := (saved 3 (by decide) hi).state.expose.size
  rw [Offers,off,JoinPick.RootCursor] at offers
  exact Uniform2752.JoinState.Frame.earlier (B := (p.child 2).batch) (D := (p.child 3).batch)
    offers (seen.1.trans dx) (seen.2.trans py)

#print axioms Offers.prior_eq
end
end Alias29.U2752.JoinSweep

import SignLogRingSeek2752
import SignLogOwnerOutcome2752
import SignLogOwnerReadCells2752
import SignLogOwnerSelection2752
import SignLogOwnerPaired2752

/-! One successful physical callback suffices when the two
offers read matching cells. See SignLogOwnerSlots2752.md. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.SignerLog.Scan.TargetStages (Prepared)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry (PairedStop)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening (Typed)
open Uniform2752.Digest (Place)
open PathWire (profile owner ownerRow observed slot ownerStart ownerNode Siblings
  Header Linked MenuLinks ZeroPads)
open Stores.OwnerOffer (regs query Pair)
open Stores.OwnerOffer.Callback (Done)
open OwnerCodec (tip)
open OwnerFinish (OpeningReads Ranges input)

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {s t u v d old : MachineState} {p : Place} {a : BitVec 256}
    {hash : Hash}

namespace Attached.Route.Records
open Stores.OwnerOffer (OfferCells)
open PathWire (OwnerCells)
open OwnerFinish (ReadCells)

theorem paired_selected {start model : MachineState} {i j b : ℕ}
    (left : Prefix SignerLog.image hash ownerStop start t i)
    (right : Prefix SignerLog.image hash ownerStop model v j)
    (cost : i + 84845 ≤ b) (room : j + 84845 ≤ CYCLE_LIMIT)
    (f : Records p a old d s)
    {sa : Alias29.Contest.SaltWire.Salt} (ready : Prepared p a sa u)
    (first : Done (OwnerFinish.tree (owner (profile p))) s t (hash (query s)))
    (second : Done (OwnerFinish.tree (owner (profile p))) u v (hash (query u)))
    (hit : t.getReg .x10 = 1) (pair : Pair (regs s))
    (header : Header s)
    (links : Linked (profile p) (ownerRow a (profile p)) s) (menu : MenuLinks (tip (ownerRow a (profile p)) (observed (profile p) (ownerRow a (profile p)) s) s))
    (small : f.Bounded) (pads : ZeroPads old)
    (ok : Ranges (input (ownerRow a (profile p)) (observed (profile p) (ownerRow a (profile p)) s) s (hash (query s))))
    (cells : OwnerCells (profile p) (ownerRow a (profile p)) s u) (offer : OfferCells s u)
    (fixed : FixedHead s u)
    (read : ReadCells (tip (ownerRow a (profile p)) (observed (profile p) (ownerRow a (profile p)) s) s) (tip (ownerRow a (profile p)) (observed (profile p) (ownerRow a (profile p)) u) u) (hash (query s))) :
    PairedStop hash start model b := by
  have hit' := (offer.selection cells first second).mpr hit
  refine ⟨t,v,i,j,left,right,Or.inl ?_⟩
  suffices okBoth : Typed t ∧ Typed v from ⟨okBoth.1,okBoth.2,cost,room⟩
  refine f.paired ready.buffers first second hit hit' pair (cells.pair pair) header ready.header
    links (cells.linked links) menu (read.menu menu) small pads ok cells.nodes
    fixed ?_
  rw [offer.query_eq cells]
  exact read.opening

#print axioms paired_selected
end Attached.Route.Records
end Alias29.U2752.Signer.Scan

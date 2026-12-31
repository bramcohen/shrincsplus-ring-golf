import SignLogCapChildNamedPack2752
import SignLogOwnerCell2752
import SignLogCapOwnerMachine2752

/-! See docs/reduction/SignLogCapChildNamedCells2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
open ShrincsGolf RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders (TreeModel lowBits stopStep)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue tipValue)
open Uniform2752.Digest (Place)
open Uniform2754.Calls
open Alias29.U2752.SignerLog
open Signer.MenuChain (Triple)
set_option exponentiation.threshold 600
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {p : Place} {x y : Endpoint} {l r : Triple} {s : MachineState} {g : Hash}

open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.U2752.SignerLog.Scan.TargetStages (ownerHash permitted)
open Uniform2752.GiveUp.LogRows (Header R drawSplit place)
open Uniform2752.Asked (projected)
open scoped Classical

variable {D : Finset Query} {b c : ℕ}

theorem atCells (hdr : Header D 0 p b c) (one : ∀ q : Query, q.1 = 0 → q ∈ D)
    (v : R D 0 p → Ans) (inside : ∀ j : R D 0 p, g j.val.val = v j) :
    Agrees p (ownerHash p g) (((drawSplit hdr.draw).equiv v).1 ∘ Atom.cell hdr one) := by
  intro a
  have ok : permitted (.leaf p) (a.query p) :=
    ⟨fun e => (a.fields p).unframed (congrArg BitVec.toNat e),fun _ eq => Option.some.inj (eq.symm.trans (a.row p))⟩
  rw [ownerHash,projected,if_pos ok]
  exact (inside (a.coord one p)).symm

theorem installedCells (hdr : Header D 0 p b c) (one : ∀ q : Query, q.1 = 0 → q ∈ D)
    (u : D → Ans) (v : R D 0 p → Ans) :
    Agrees p (ownerHash p (Alias29.Contest.extend D ∅ ((place (R D 0 p)).install u v)))
      (((drawSplit hdr.draw).equiv v).1 ∘ Atom.cell hdr one) := by
  apply atCells
  intro j
  rw [Alias29.Contest.extend,dif_pos j.val.property]
  exact (place (R D 0 p)).fresh u v j

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
end

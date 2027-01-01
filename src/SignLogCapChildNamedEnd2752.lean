import SignLogCapChildNamedWalk2752
/-! See docs/reduction/SignLogCapChildNamedPackets2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders (TreeModel lowBits stopStep)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue tipValue)
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.Digest (Place)
open Uniform2754.Calls
open Alias29.U2752.SignerLog
open Signer.MenuChain (Triple)
set_option exponentiation.threshold 600
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {p : Place} {x y : Endpoint} {l r : Triple} {s : MachineState} {g : Hash}

open Signer.MenuChain (walk absorb serial zero)
open Signer.MenuMiss (header)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (chain)
variable {a : Atom → Ans}

theorem walkSeven (ok : Agrees p g a) (hp : (s.getMem 4320).toNat = Keys.pos p)
    (row : Fin 2) (site : Fin 256) (d : Nat) (u : Represents l x) :
    Represents (Signer.MenuChain.walk g (header s) (baseAt row site) d 7 l).1
      (TipRead.links a row site x) := by
  have r := walkResult ok hp row site d 7 le_rfl u
  rw [iterSeven] at r
  exact r

theorem endValue (ok : Agrees p g a) (hp : (s.getMem 4320).toNat = Keys.pos p)
    (row : Fin 2) (site : Fin 256) (d : Nat) (n : Fin 5)
    (u : Represents l x) (v : Represents r y) :
    Represents (chain g (header s) (baseAt row site) d n.val l r).1
      (TipRead.links a row site (menuDec (a (.ring row site 7 n x y)))) :=
  walkSeven ok hp row site d (pair ok hp row site n u v)

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
end

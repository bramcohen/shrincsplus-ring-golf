import SignLogCapChildNamedRing2752
import SignLogCapChildNamedReply2752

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

open Signer.MenuChain (absorb pairTag serial)
open Signer.MenuMiss (header)
variable {a : Atom → Ans}

def baseAt (row : Fin 2) (site : Fin 256) := site.val * 2^14 + row.val * 2^26 + 256

theorem call (ok : Agrees p g a) (hp : (s.getMem 4320).toNat = Keys.pos p)
    (row : Fin 2) (site : Fin 256) (d : Fin 8) (n : Fin 5) (tag : Word)
    (eq : tag.toNat = serialNo row site d n) (u : Represents l x) (v : Represents r y) :
    Represents (absorb g (header s) tag l r) (menuDec (a (.ring row site d n x y))) := by
  rw [ok,absorb,Signer.MenuChain.query,queryEq _ _ (ringPacked hp row site d n tag eq u v)]
  exact unpacked _

theorem pair (ok : Agrees p g a) (hp : (s.getMem 4320).toNat = Keys.pos p)
    (row : Fin 2) (site : Fin 256) (n : Fin 5) (u : Represents l x) (v : Represents r y) :
    Represents (absorb g (header s) (pairTag (baseAt row site) n.val) l r)
      (menuDec (a (.ring row site 7 n x y))) := by
  refine call ok hp row site 7 n _ ?_ u v
  have := row.isLt
  have := site.isLt
  have := n.isLt
  simp only [pairTag,Signer.MenuChain.w,BitVec.toNat_ofNat,baseAt,serialNo,
    show (7 : Fin 8).val = 7 from rfl]
  omega

theorem link (ok : Agrees p g a) (hp : (s.getMem 4320).toNat = Keys.pos p)
    (row : Fin 2) (site : Fin 256) (d : Fin 8) (u : Represents l x) :
    Represents (absorb g (header s) (serial (baseAt row site) d.val) l Signer.MenuChain.zero)
      (menuDec (a (.ring row site d 0 x 0))) := by
  refine call ok hp row site d 0 _ ?_ u Represents.zero
  have := row.isLt
  have := site.isLt
  have := d.isLt
  simp only [serial,Signer.MenuChain.w,BitVec.toNat_ofNat,baseAt,serialNo,Fin.val_zero]
  omega

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
end

import SignLogCapChildNamedPayload2752
import SignLogCapChildNamedCall2752

/-! See docs/reduction/SignLogCapChildQuarterLoad2752.md. -/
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

open Signer.MenuChain (packet pairTag absorb)
open Signer.MenuMiss (header)
variable {a : Atom → Ans}

theorem initialPacked (hp : (s.getMem 4320).toNat = Keys.pos p)
    (site : Fin 256) (n : Fin 5) (l r : Triple) :
    packed (packet (header s) (pairTag (baseAt 1 site) n.val) l r) =
      (Atom.ring 1 site 7 n (fields l r).1 (fields l r).2).code p := by
  have tag : (pairTag (baseAt 1 site) n.val).toNat = serialNo 1 site 7 n := by
    have := site.isLt
    have := n.isLt
    simp only [pairTag,Signer.MenuChain.w,BitVec.toNat_ofNat,baseAt,serialNo,
      show (7 : Fin 8).val = 7 from rfl,show (1 : Fin 2).val = 1 from rfl]
    omega
  rw [payload_words,ringHeader hp,tag,payload_split,← Nat.add_assoc]
  rfl

theorem initialCall (ok : Agrees p g a) (hp : (s.getMem 4320).toNat = Keys.pos p)
    (site : Fin 256) (n : Fin 5) (l r : Triple) :
    Represents (absorb g (header s) (pairTag (baseAt 1 site) n.val) l r)
      (menuDec (a (.ring 1 site 7 n (fields l r).1 (fields l r).2))) := by
  rw [ok,absorb,Signer.MenuChain.query,queryEq _ _ (initialPacked hp site n l r)]
  exact unpacked _

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
end

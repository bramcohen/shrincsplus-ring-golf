import SignLogCapChildNamedWords2752
import SignLogOwnerAtom2752
import SignLogCapChildJoin2752
import SignLogCapChildPacket2752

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

theorem queryEq (a : Atom) (f : Nat → Word) (eq : packed f = a.code p) :
    mkQuery 1 (by decide) f = a.query p := by
  exact byNumber (mkQuery 1 (by decide) f) (a.query p) rfl
    ((mkNumber f).trans (eq.trans (Atom.read p a).symm))

def Agrees (p : Place) (g : Hash) (a : Atom → Ans) := ∀ q : Atom, a q = g (q.query p)

def Represents (l : Triple) (x : Endpoint) :=
  l.lo.toNat + l.mid.toNat * 2^64 + l.hi.toNat * 2^128 = x.val

theorem Represents.high (a : Represents l x) : l.hi.toNat < 2 := by
  have := x.isLt
  unfold Represents at a
  omega

theorem Represents.zero : Represents Signer.MenuChain.zero 0 := rfl

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
end

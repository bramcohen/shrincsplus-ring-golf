import SignHeadTransfer
import SignWinningVerify2752

/-! Split the packer conditions into the fixed data at the owner
seek and the data read from the actual winning offer. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Contest Uniform2752
open Uniform2752.Digest (Place Mark)
open Attached.Route (HeadTrail OwnerInputs SaltRecords)
open Attached.Route.HeadTrail (Earlier Opening)
open RingRows (Run)
open PathWire (owner ownerRow observed Linked Header MenuLinks ZeroPads)
open OwnerCodec (tip)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {s z u t root old entry d : MachineState} {p : Place} {a : BitVec 256}
  {h : Tree} {q : Hash} {k b n j : Nat} {m : Message} {mark : Mark}
  {history : Loop.History Place}
attribute [local irreducible] SaltWire.index SaltWire.hide

local notation "picked" => ownerRow a (PathWire.profile p)
local notation "pairs" => observed (PathWire.profile p) picked u

/-- The part already fixed at the first owner seek. -/
structure FixedInputs (f : SaltRecords p a old d z) : Prop where
  header : Header z
  seen : HeadTrail f.prior
  data : HeadTrail.Inputs f.prior
  zero : ZeroPads old
  earlier : Earlier (PathWire.profile p) z

/-- Link, sibling and opening data that depend on the offer. -/
structure LastInputs (g : Attached.Route.Records p a old d u) : Prop where
  links : Linked (PathWire.profile p) picked u
  menu : MenuLinks (tip picked pairs u)
  small : g.Bounded
  opening : Opening (tip picked pairs u)

variable {f : SaltRecords p a old d z}

theorem FixedInputs.move (data : FixedInputs f) (keep : OwnerInputs z u) :
    FixedInputs (keep.records f) :=
  ⟨keep.header data.header,keep.trail (f := f) data.seen,keep.bounds (f := f) data.data,
    data.zero,keep.earlier data.earlier⟩

theorem FixedInputs.pack (data : FixedInputs f) (keep : OwnerInputs z u)
    (hit : AttachedEntry entry q old d n j a p) (last : LastInputs (keep.records f).toRecords) :
    PackInputs (keep.records f).toRecords :=
  ⟨last.links,last.menu,last.small,data.zero,
    keep.sources (f := f) data.seen data.data hit data.earlier last.opening⟩

/-- The actual last-offer inputs suffice at the callback, with the
source bounds recovered from the earlier fixed inputs. -/
theorem Winner.fixed_issue (w : Winner h q root u t k)
    (caller : h.link = (Attached.Route.height p).link)
    (data : FixedInputs f) (keep : OwnerInputs z u)
    (pre : Run q s u b) (hit : AttachedEntry entry q old d n j a p)
    (loaded : Loop.Loaded entry m) (hn : n < 2^25)
    (answer : q (SaltWire.index entry q (2^25 - (n+1))) = a)
    (pick : Digest.select mark history a = some p)
    (last : LastInputs (keep.records f).toRecords) :
    Issued (keep.records f).toRecords q m mark s (b+1) :=
  w.issue caller _ (keep.header data.header) pre (keep.records f).salt hit loaded hn answer pick
    (data.pack keep hit last)

#print axioms FixedInputs.move
#print axioms FixedInputs.pack
#print axioms Winner.fixed_issue
end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch

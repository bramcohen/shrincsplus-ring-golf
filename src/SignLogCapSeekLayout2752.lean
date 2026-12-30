import SignOwnerOfferCode
import SignLogHeadChain2752

/-! The address layout of the S11 owner seek invariant: heap frames, slot starts,
capacities and moduli by depth, record headers and the installed byte tables. These are
the first definitions of docs/reduction/SignLogSeekInvariant2752.md on
bramcohen/astra-w18-seek (cf959cc9fa), verbatim. They sit apart from the state predicates
so that arithmetic about them has cheap imports. -/
set_option autoImplicit false

namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree)

abbrev M := MachineState
abbrev Counts := Nat → Nat
abbrev w (a : Nat) : Word := BitVec.ofNat 64 a
abbrev rd := Append.pointer
def height : Tree → Nat
  | .four => 4 | .five => 5 | .six => 6
def cap (l : Tree) (i : Nat) : Nat :=
  let cs : List Nat := match l with
    | .four => [0,12250,2640,1250,616]
    | .five => [0,12250,2640,1250,162,274]
    | .six => [0,12250,2640,1250,162,77,211]
  (cs[Nat.log2 i]?).getD 0
def md (l : Tree) (i : Nat) : Nat :=
  let ms : List Nat := match l with
    | .four => [128,512,512,256,0]
    | .five => [128,512,512,16,256,0]
    | .six => [128,512,512,16,16,256,0]
  (ms[Nat.log2 i]?).getD 0
def fr (i : Nat) := w (0x101000+64*i)
def start (l : Tree) (i : Nat) :=
  0x104000 + ((List.range i).map (fun j => 72*cap l j)).sum
def slot (l : Tree) (i j : Nat) := w (start l i + 32*j)
def lim (l : Tree) (i : Nat) := slot l i (cap l i)
def node (l : Tree) (i : Nat) := 2 ≤ i ∧ i < 2^(height l+1)
def area (l : Tree) (x : Word) :=
  ∃ i j, node l i ∧ j < cap l i ∧ x = slot l i j
def hdr (l : Tree) (i : Nat) :=
  let d := Nat.log2 i
  w (1536 + (height l-1-d)*2^28 + (i-2^d)*2^16)
def byteAt (s : M) (a : Nat) := (s.getByte (w a)).toNat
def idx (u : M) (j b : Nat) := byteAt u (0xffb400+2*j+b)

end Alias29.U2752.LogHeads.Bucket.Site.S11

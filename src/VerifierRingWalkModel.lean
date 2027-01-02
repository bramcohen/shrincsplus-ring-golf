import VerifierRingWalkCost

/-! A computation on the decoded ring fields. Both sibling and owner
use the same ordinary unary chain. The pair is the sole use of the
quarter nonce, on row 1. -/
namespace Alias29.U2752.Verifier.RingWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Accepted good)
open Forward (value rowCap slot)
open Unary (Node)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1100000
attribute [local irreducible] Forward.item Forward.serial

structure Inputs where
  header : Word
  nonce : Word
  mark : Nat → Node

def label (v : RingSibling.Label) : Node := ⟨v.lo,v.mid,v.hi⟩
def limb (v : Node) : RingPair.Label := ⟨v.lo,v.mid,v.high⟩
def owner (s : MachineState) := label (RingSibling.node s)
def children (s : MachineState) := (owner s,label (RingSibling.peer s))

def ownBase (a : Accepted) (i : Nat) :=
  BitVec.ofNat 64 (Forward.address i (Forward.column (Forward.seed a) (Forward.route a) (i+1)) 0)
def otherBase (a : Accepted) (i : Nat) :=
  BitVec.ofNat 64 (Forward.address i (Forward.sibling (Forward.seed a) (Forward.route a) i) 0)

/-- The owner has finished its unary chain. Climb the sibling's chain
and arrange the two results in the order indicated by the route bit. -/
def ordered (h : Hash) (a : Accepted) (d : Inputs) (i : Nat) (x : Node) :=
  let y := Unary.ordinary h d.header (otherBase a i) (value a i) (d.mark i)
  if Forward.direction (Forward.route a) i = 0 then (x,y) else (y,x)

def serial (a : Accepted) (d : Inputs) (i : Nat) :=
  let plain := Unary.tag (ownBase a i) (rowCap i)
  if i = 1 then plain ||| d.nonce else plain

def request (a : Accepted) (d : Inputs) (i : Nat) (p : Node × Node) :=
  ShrincsGolfCandidate.S2795.Wire.mkQuery 1 le_rfl
    (RingPair.words d.header (serial a d i) (limb p.1) (limb p.2))

def parent (h : Hash) (a : Accepted) (d : Inputs) (i : Nat) (p : Node × Node) :=
  Unary.ordinary h d.header (ownBase a i) (rowCap i)
    (Unary.decode (h (request a d i p)) 131)

def descend (h : Hash) (a : Accepted) (d : Inputs) : Nat → Node → Node × Node
  | 0, x => ordered h a d 0 x
  | i+1, x => descend h a d i (parent h a d i (ordered h a d (i+1) x))

variable {a : Accepted} {s t u v : MachineState} {h : Hash} {i j n m : Nat} {w : Word} {d : Inputs} {x : Node} {p : Node × Node}

theorem own_base (pos : Forward.Position a i w) (hi : i < 45) :
    RingPair.base i w = ownBase a i := by
  have eq : (RingPair.base i w).toNat = Forward.address i (extractHalfword w 0).toNat 0 :=
    RingPair.base_nat hi w
  rw [ownBase,← pos.own,← eq,BitVec.ofNat_toNat]
  rfl

theorem other_base (pos : Forward.Position a i w) (hi : i < 46) :
    RingSibling.baseTag i w = otherBase a i := by
  have eq := RingSibling.tag_nat hi w 0 (by decide)
  rw [RingSibling.tag_zero,Nat.mul_zero,Nat.add_zero] at eq
  change (RingSibling.baseTag i w).toNat = Forward.address i (extractHalfword w 1).toNat 0 at eq
  rw [otherBase,← pos.sib,← eq,BitVec.ofNat_toNat]
  rfl

private theorem same_query (hd stamp : Word) (x : RingSibling.Label) :
    RingSibling.query hd stamp x = Unary.query hd stamp (label x) := by
  have words : RingSibling.words hd stamp x = Unary.words hd stamp (label x) := by
    funext j
    rcases j with _|_|_|_|_|_|_|_|j <;> rfl
  rw [RingSibling.query,Unary.query,words]

theorem climb (h : Hash) (hd : Word) (i : Nat) (w : Word) (n : Nat) (x : RingSibling.Label) :
    label (RingSibling.climb h hd i w n x) =
      Unary.ordinary h hd (RingSibling.baseTag i w) n (label x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [RingSibling.climb,ih,Unary.ordinary,same_query]
    rfl

end Alias29.U2752.Verifier.RingWalk

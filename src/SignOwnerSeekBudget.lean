import SignOwnerSeekFunds

/-! At installation END equals START and every row has a fixed slot
capacity. Read the capacities off all the installed frames and evaluate
the first-pass allowance at each height. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word Span loc Kept)
open Uniform2752.JoinLabel (divisor)
open Lazy (frame_nat frame_span)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {h : Height} {s t u : MachineState} {i j k n m r cap : Nat} {c : Nat → Nat}
variable {d e : Nat → Nat} {q : Hash} {v w : MachineState} {a b : Nat}
open Lazy (source peer count)
open Attached.Route (WalkFrame OwnerInputs)

def allowance : Height → Nat
  | .four => 521018
  | .five => 470298
  | .six => 704826

def scheduled : List Nat → Nat → Nat
  | [],_ => 0
  | d::ds,i => i*((if ds.isEmpty then 49 else 1)*d) + scheduled ds (2*i)

def Shape (w : Nat) : List Nat → Nat → Prop
  | [],i => i = 2*w
  | d::ds,i => d < 2^27 ∧ (if ds.isEmpty then i = w else 2*i ≤ w) ∧ Shape w ds (2*i)

private theorem shape (h : Height) : Shape h.count (capacity h) 1 := by
  cases h <;> simp only [capacity,List.cons_append,List.nil_append,Shape] <;> decide

private theorem amount (h : Height) : scheduled (capacity h) 1 = allowance h := by
  cases h <;> decide

private theorem slot_count {leaf : Bool} {p o : Word} (bound : cap < 2^27)
    (b : Bounds h s i 0) (node : Node i leaf p (atByte (32*cap)) o s) :
    slots s i = cap := by
  have endEq : endAt s i = p.toNat % 2^32 := by
    have z : word s (framePtr i) 4 = extend p := congrArg (BitVec.zeroExtend 64) node.finish
    rw [endAt,z,extend,BitVec.truncate_eq_setWidth,BitVec.zeroExtend,
      BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_setWidth]
  have lim : limitAt s i = (p.toNat+32*cap) % 2^32 := by
    have z : word s (framePtr i) 8 = extend (p+atByte (32*cap)) :=
      congrArg (BitVec.zeroExtend 64) node.limit
    rw [limitAt,z,extend,BitVec.truncate_eq_setWidth,BitVec.zeroExtend,
      BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_setWidth,
      BitVec.toNat_add,atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 32*cap < 2^64 by omega),
      Nat.mod_mod_of_dvd _ (show 2^32 ∣ 2^64 by decide)]
  have size := b.size
  rw [endEq,lim] at size
  rw [slots,endEq,lim]
  omega

private theorem row (lo : 1 ≤ i) (same : ∀ k < i, rate h (i+k)*slots s (i+k) = a) :
    funds h s (2*i-1) = funds h s (i-1) + i*a := by
  have chunk (k : Nat) (le : k ≤ i) : funds h s (i-1+k) = funds h s (i-1) + k*a := by
    induction k with
    | zero => simp only [Nat.zero_mul,Nat.add_zero]
    | succ k ih =>
      rw [show i-1+(k+1) = i-1+k+1 by omega,funds,ih (by omega),
        show i-1+k+1 = i+k by omega,same _ le,Nat.succ_mul,Nat.add_assoc]
  rw [show 2*i-1 = i-1+i by omega,chunk i le_rfl]

theorem funds_of_nodes {ds : List Nat} {p : Word} (inv : Inventory h s (fun _ => 0))
    (nodes : Nodes ds i p s) (ok : Shape h.count ds i) (lo : 1 ≤ i) :
    remaining h s = funds h s (i-1) + scheduled ds i := by
  induction ds generalizing i p with
  | nil =>
    rw [Shape] at ok
    rw [remaining,ok,scheduled,Nat.add_zero]
  | cons z zs ih =>
    rw [Shape] at ok
    rw [Nodes] at nodes
    obtain ⟨bound,kind,rest⟩ := ok
    have same (k : Nat) (lt : k < i) :
        rate h (i+k)*slots s (i+k) = (if zs.isEmpty then 49 else 1)*z := by
      have hi : i+k < 2*h.count := by split at kind <;> omega
      rw [slot_count bound (inv.cells _ (by omega) hi) (nodes.1 k lt),rate]
      split at kind <;> split <;> first | rfl | omega
    rw [ih nodes.2 rest (by omega),row lo same,scheduled,Nat.add_assoc]

theorem installed (e : Installed h s) : remaining h s = allowance h := by
  rw [funds_of_nodes (.installed e) e.nodes (shape h) le_rfl,amount]
  exact Nat.zero_add _

#print axioms installed
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek

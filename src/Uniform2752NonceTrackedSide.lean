import Uniform2752NonceMixedReads

/-! NonceTrackedSides2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Signer.MenuMiss (nonce degree quarter serial parent)
open Signer.MenuChain (spec)
open Uniform2752.Digest (Place)
open Cache (Slot Paired Growth quarterSlot quarterAddr copies)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count (InsertCalls)
open QuarterPath (Arm)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000

variable {h : Height} {L M : Finset (Slot h)} {s t u v : MachineState}
  {q g : Hash} {p : Place} {o : Fin h.count} {i : Fin 2} {k : Fin 25}

structure TrackedSide (q g : Hash) (p : Place) (o : Fin h.count) (i : Fin 2) (k : Fin 25)
    (L : Finset (Slot h)) (s t : MachineState) : Prop where
  high : Stores.Menu.High s t
  degrees : Stores.Menu.Degrees t
  arm : ∀ {a b u v : MachineState} {H : Word} {j : Fin 2} {n : Fin 5},
    KeptCopy s a → KeptCopy t b → Chain.Header p H → nonce a k.val j.val = n.val →
    Arm o.val i.val k.val j.val n.val H a u → Arm o.val i.val k.val j.val n.val H b v →
    (spec g v H (serial o.val i.val j.val) (degree b 1) n.val).1 =
    (spec q u H (serial o.val i.val j.val) (degree a 1) n.val).1 ∧
      InsertCalls (p := p) g (quarterSlot o i j n)
        (Chain.requests g v H (serial o.val i.val j.val) n.val)
  link : ∀ {M : Finset (Slot h)} {a b u v : MachineState} {H : Word} {l r : Fin 5},
    Growth q p L M s a → Paired M a b → Chain.Header p H →
    nonce a k.val 0 = l.val → nonce a k.val 1 = r.val →
    quarterSlot o i 0 l ∈ M → quarterSlot o i 1 r ∈ M →
    HalfPath.Linked o i k l r a → HalfPath.Linked o i k l r b →
    u.mem = a.mem → v.mem = b.mem →
    u.getReg .x6 = quarter o.val i.val 0 l.val → u.getReg .x7 = quarter o.val i.val 1 r.val →
    v.getReg .x6 = quarter o.val i.val 0 l.val → v.getReg .x7 = quarter o.val i.val 1 r.val →
    (spec g v H (parent o.val i.val) (degree b 0) 0).1 =
    (spec q u H (parent o.val i.val) (degree a 0) 0).1 ∧
      InsertCalls (p := p) g (Cache.halfSlot o i k)
        (Chain.requests g v H (parent o.val i.val) 0)

theorem TrackedSide.move (d : TrackedSide q g p o i k L s t) (l : KeptCopy s u)
    (r : KeptCopy t v) (growth : Growth q p L M s u) : TrackedSide q g p o i k M u v := by
  refine ⟨?_,d.degrees.keep (r.inputs 5120 (by decide)),?_,?_⟩
  · intro z hz
    exact (r.inputs z (by omega)).trans ((d.high z hz).trans (l.inputs z (by omega)).symm)
  · intro a b x y H j n f e
    exact d.arm (H := H) (u := x) (v := y) (j := j) (n := n) (copies l f) (copies r e)
  · intro N a b x y H m n step
    exact d.link (H := H) (u := x) (v := y) (b := b) (l := m) (r := n) (growth.trans step)

theorem GoodAt.noCalls {K : Slot h → Prop} {n : ℕ}
    (path : Chain.Listed p g s t n []) : GoodAt p g K s t n :=
  ⟨path.1,[],path.2.1,by simp⟩

#print axioms TrackedSide.move
#print axioms GoodAt.noCalls
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Sides
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Alias29.U2752.Signer.Scan.Stores.Cached (Args Valid ptr Side WalkRegs)
open Uniform2752.Digest (Place)
open Issue (ownerStop)
open Cache (Slot Paired Hot addrOf halfSlot halfAddr credit)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

variable {h : Height} {L : Finset (Slot h)} {s t u v : MachineState} {g : Args} {p : Place}
  {o : Fin h.count} {i : Fin 2} {k : Fin 25}


def TrackedProbe (q z : Hash) (p : Place) (g : Args) (o : Fin h.count)
    (L : Finset (Slot h)) (s t : MachineState) :=
  ∀ {M : Finset (Slot h)} {u v : MachineState},
    KeptCopy s u → KeptCopy t v → Cache.Growth q p L M s u →
    ∀ (i : Fin 2) (k : Fin 25), (u.getByte (g.table i.val)).toNat = k.val →
      TrackedSide q z p o i k M u v

theorem TrackedProbe.move {q z : Hash} {M : Finset (Slot h)} (d : TrackedProbe q z p g o L s t)
    (l : KeptCopy s u) (r : KeptCopy t v) (grow : Cache.Growth q p L M s u) :
    TrackedProbe q z p g o M u v := by
  intro N a b left right more
  exact d (Cache.copies l left) (Cache.copies r right) (grow.trans more)

#print axioms TrackedProbe.move
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Sides

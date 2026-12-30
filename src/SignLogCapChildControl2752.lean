import SignLogCapBankArrival2752

/-! See docs/reduction/SignLogCapChildControl2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree count)
open Signer.Scan.Attached.Route (OwnerInputs)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open SignerLog.Scan.OfferWire (FieldsAt)
open LogCap.OwnerPass (pad slots)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def controlAddr (q : Word) :=
  q.toNat < 0x1928 ∨ (0x28200 ≤ q.toNat ∧ q.toNat < 0x40000) ∨
  (0x70000 ≤ q.toNat ∧ q.toNat < 0x80000) ∨ 0xff6000 ≤ q.toNat ∨
  q = 0x100000 ∨ q = 0x100010

def ControlMemory (s t : MachineState) :=
  ∀ q, controlAddr q → t.getMem q = s.getMem q

structure AtChild (l : Tree) (p : Place) (c : Fin (newCT 0)) (s : MachineState) : Prop where
  ctrl : s.getReg .x3 = 0x100000
  base : s.getReg .x2 = 0x18d0
  link : s.getMem 0x100000 = l.link
  table : Signer.OfferZero.Table s
  fields : FieldsAt s p
  carry : (s.getMem 0x18f0).toNat = c.val
  more : count s ≠ 0
  twins : s.getReg .x26 = 0

variable {s t : MachineState} {l : Tree} {p : Place} {c : Fin (newCT 0)}
    {b : Bool} {d : Word} {P : Word → Prop}

theorem ControlMemory.inputs (a : ControlMemory s t) : OwnerInputs s t :=
  fun q bound => a q (by unfold controlAddr; omega)

theorem ControlMemory.countEq (a : ControlMemory s t) : count t = count s := by
  unfold count
  rw [WordMem.getWord32_eq,WordMem.getWord32_eq,a _ (by unfold controlAddr; decide)]

theorem ControlMemory.counters (a : ControlMemory s t) : pad t = pad s ∧ slots t = slots s := by
  unfold pad slots
  rw [a _ (by unfold controlAddr; decide),a.countEq]
  exact ⟨rfl,rfl⟩

theorem AtChild.control (a : AtChild l p c s) (mem : ControlMemory s t)
    (root : t.getReg .x4 = 0x101040) (ctrl : t.getReg .x3 = s.getReg .x3)
    (base : t.getReg .x2 = s.getReg .x2) (twins : t.getReg .x26 = s.getReg .x26) :
    Control l p c t := by
  refine ⟨root,ctrl.trans a.ctrl,base.trans a.base,
    (mem _ (by unfold controlAddr; decide)).trans a.link,?_,?_,?_,?_,twins.trans a.twins⟩
  · intro k hk j hj
    have addr := Signer.OfferZero.ptr_nat hk hj
    rw [mem _ (by unfold controlAddr; omega)]
    exact a.table k hk j hj
  · constructor
    · rw [mem _ (by unfold controlAddr; decide)]
      exact a.fields.pos
    · intro i
      rw [mem _ (by fin_cases i <;> unfold controlAddr <;> decide)]
      exact a.fields.digitAt i
  · rw [mem _ (by unfold controlAddr; decide)]
    exact a.carry
  · rw [mem.countEq]
    exact a.more

theorem Inserted.keepChild (ins : Inserted (.owner l) s t d)
    (node : s.getReg .x4 = (Site.owner l).childFrame b)
    (q : Word) (above : q ≠ alignToDword d) (below : q ≠ (Site.owner l).childFrame b) :
    (raised ((Site.owner l).returned t)).getMem q = s.getMem q := by
  have frame : alignToDword (t.getReg .x4+4) = (Site.owner l).childFrame b := by
    rw [ins.regs .x4 (by decide),node]
    cases l <;> cases b <;> decide
  change ((t.setReg .x16 (t.getReg .x8+32)).setWord32 (t.getReg .x4+4)
    ((t.getReg .x8+32).truncate 32)).getMem q = _
  refine Eq.trans (b := t.getMem q) ?_ ((congrFun ins.mem q).trans (MachineState.getMem_setMem_ne above))
  exact MachineState.getMem_setMem_ne (fun e => below (e.trans frame))

theorem Inserted.controls (ins : Inserted (.owner l) s t d)
    (pool : Pool P) (cell : LinkCell P d) (node : s.getReg .x4 = (Site.owner l).childFrame b) :
    ControlMemory s (raised ((Site.owner l).returned t)) := by
  obtain ⟨lo,hi,_⟩ := pool.link cell
  intro q addr
  apply ins.keepChild node
  · intro e
    rw [e] at addr
    unfold controlAddr at addr
    rcases addr with a|a|a|a|a|a
    · omega
    · omega
    · omega
    · omega
    · rw [a] at lo; exact absurd lo (by decide)
    · rw [a] at lo; exact absurd lo (by decide)
  · intro e
    rw [e] at addr
    cases l <;> cases b <;> exact absurd addr (by unfold controlAddr; decide)

end Alias29.U2752.LogHeads.Bucket.Site

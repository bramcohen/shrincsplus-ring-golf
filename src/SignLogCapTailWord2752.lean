import SignLogCapTreeFrame2752
import SignLogCapDual2752
import SignLogCapPick2752

/-! See docs/reduction/SignLogCapTailWord2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Entry Tree)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

structure Pool (P : Word → Prop) : Prop where
  entry : ∀ x, P x → Entry x
  separate : ∀ x, P x → ∀ y, P y →
    x = y ∨ x.toNat+32 ≤ y.toNat ∨ y.toNat+32 ≤ x.toNat

def LinkCell (P : Word → Prop) (d : Word) :=
  (0x104000 ≤ (alignToDword d).toNat ∧ (alignToDword d).toNat < 0x800000 ∧
    ∀ x, P x → (alignToDword d).toNat+8 ≤ x.toNat ∨ x.toNat+32 ≤ (alignToDword d).toNat) ∨
  ∃ y, P y ∧ d = y+28

variable {P : Word → Prop} {d : Word} {s t : MachineState} {l : Tree} {b : Bool}

theorem Pool.link (pool : Pool P) (cell : LinkCell P d) :
    0x104000 ≤ (alignToDword d).toNat ∧ (alignToDword d).toNat < 0x800000 ∧
    ∀ x, P x → (alignToDword d).toNat+8 ≤ x.toNat ∨ x.toNat+24 ≤ (alignToDword d).toNat := by
  rcases cell with ⟨lo,hi,away⟩|⟨y,hy,rfl⟩
  · refine ⟨lo,hi,?_⟩
    intro x hx
    have out := away x hx
    omega
  have e := pool.entry y hy
  unfold Entry at e
  have pos : (alignToDword (y+28)).toNat = y.toNat+24 := by
    have off : (28 : Word).toNat = 28 := rfl
    rw [alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)]
    omega
  refine ⟨by omega,by omega,?_⟩
  intro x hx
  rcases pool.separate x hx y hy with rfl|a|a <;> omega

theorem Inserted.treeFrame (ins : Inserted (.owner l) s t d) (pool : Pool P)
    (cell : LinkCell P d) (node : s.getReg .x4 = (Site.owner l).childFrame b) :
    TreeFrame P s (raised ((Site.owner l).returned t)) := by
  obtain ⟨lo,hi,away⟩ := pool.link cell
  have frame : alignToDword (t.getReg .x4+4) = (Site.owner l).childFrame b := by
    rw [ins.regs .x4 (by decide),node]
    cases l <;> cases b <;> decide
  have near : 0x100000 ≤ ((Site.owner l).childFrame b).toNat ∧
      ((Site.owner l).childFrame b).toNat < 0x104000 := by cases l <;> cases b <;> decide
  have keep (q : Word) (ne : q ≠ (Site.owner l).childFrame b) (sep : q ≠ alignToDword d) :
      (raised ((Site.owner l).returned t)).getMem q = s.getMem q := by
    change ((t.setReg .x16 (t.getReg .x8+32)).setWord32 (t.getReg .x4+4)
      ((t.getReg .x8+32).truncate 32)).getMem q = _
    refine Eq.trans (b := t.getMem q) ?_ ((congrFun ins.mem q).trans (MachineState.getMem_setMem_ne sep))
    exact MachineState.getMem_setMem_ne (fun eq => ne (eq.trans frame))
  have offset (x : Word) (hx : P x) (i : Word) (small : i.toNat ≤ 16) :
      (raised ((Site.owner l).returned t)).getMem (x+i) = s.getMem (x+i) := by
    have e := pool.entry x hx
    unfold Entry at e
    have out := away x hx
    have val : (x+i).toNat = x.toNat + i.toNat := BitVec.toNat_add_of_lt (by omega)
    apply keep <;> intro eq <;> have := congrArg BitVec.toNat eq <;> omega
  refine ⟨?_,?_,fun x hx => offset x hx 8 (by decide),fun x hx => offset x hx 16 (by decide)⟩
  · intro q range
    apply keep <;> intro eq <;> have := congrArg BitVec.toNat eq <;> omega
  · intro x hx
    have eq := offset x hx 0 (by decide)
    rw [show x+0 = x from BitVec.add_zero _] at eq
    exact eq

end Alias29.U2752.LogHeads.Bucket.Site

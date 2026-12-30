import SignLogCapChildControl2752

/-! See docs/reduction/SignLogCapChildControl2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open TopSeek (word field first first_eq word_eq_getWord32)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {s t : MachineState} {l : Tree} {b : Bool} {d : Word}
    {P : Word → Prop} {j : Nat}

theorem Inserted.item (ins : Inserted (.owner l) s t d)
    (pool : Pool P) (cell : LinkCell P d) (node : s.getReg .x4 = (Site.owner l).childFrame b)
    (j : Nat) :
    (Site.owner l).itemPtr (raised ((Site.owner l).returned t)) b j =
    (Site.owner l).itemPtr s b j := by
  let q := (Site.owner l).childFrame b
  have lo := (pool.link cell).1
  have ht : t.getReg .x4 = q := (ins.regs .x4 (by decide)).trans node
  have ne : q ≠ alignToDword d := by
    have small : q.toNat < 0x104000 := by unfold q; cases l <;> cases b <;> decide
    intro eq
    rw [eq] at small
    omega
  have initial : first t q = first s q := by
    have same : t.getMem q = s.getMem q :=
      (congrFun ins.mem q).trans (MachineState.getMem_setMem_ne ne)
    unfold first
    rw [same]
  have second : first (raised ((Site.owner l).returned t)) q = first t q := by
    have aligned := (child_span (Site.owner l) b).1
    rw [first_eq,first_eq,word_eq_getWord32 aligned,word_eq_getWord32 aligned]
    change (((t.setReg .x16 (t.getReg .x8+32)).setWord32 (t.getReg .x4+4)
      ((t.getReg .x8+32).truncate 32)).getWord32 (q + 0)).zeroExtend 64 =
      (t.getWord32 (q + 0)).zeroExtend 64
    rw [show q + 0 = q from BitVec.add_zero _,ht,WordMem.getWord32_setWord32_ne _ _ _ _
      (by unfold q; cases l <;> cases b <;> decide)
      (by unfold q; cases l <;> cases b <;> decide)
      (by unfold q; cases l <;> cases b <;> decide)]
    rfl
  exact congrArg (· + BitVec.ofNat 64 (32*j)) (second.trans initial)

theorem Inserted.pick (ins : Inserted (.owner l) s t d)
    (pool : Pool P) (cell : LinkCell P d) (node : s.getReg .x4 = (Site.owner l).childFrame b)
    (near : Append.parent s = s.getReg .x6) (root : s.getReg .x6 = 0x101040)
    (mode : s.getReg .x7 = 0) (left : word s 0x101040 16 = 0x101080)
    (index : (word s 0x101040 24).toNat = ordinal b j)
    (clear : word s 0x101040 28 = 0) :
    Pick (.owner l) (raised ((Site.owner l).returned t)) b j := by
  let v := (Site.owner l).returned t
  have lo := (pool.link cell).1
  have keep (q : Word) (low : q.toNat < 0x104000)
      (away : q ≠ (Site.owner l).childFrame b) : v.getMem q = s.getMem q :=
    ins.keepChild node q (fun e => by rw [e] at low; omega) away
  have cur : v.getReg .x4 = (Site.owner l).childFrame b :=
    (ins.regs .x4 (by decide)).trans node
  have par : TopSeek.field v 20 = 0x101040 := by
    rw [TopSeek.field,cur,word_eq_getWord32 (child_span (Site.owner l) b).1]
    unfold Append.parent Append.pointer at near
    rw [node] at near
    rw [WordMem.getWord32_eq] at near ⊢
    rw [keep _ (by cases l <;> cases b <;> decide) (by cases l <;> cases b <;> decide)]
    exact near.trans root
  have r : (raised v).getReg .x4 = 0x101040 := par
  have same (off : Nat) (ok : off = 16 ∨ off = 24 ∨ off = 28) :
      TopSeek.field (raised v) off = word s 0x101040 off := by
    rw [TopSeek.field,r]
    unfold word
    rw [ins.keepChild node _
      (by intro eq; rw [← eq] at lo; rcases ok with rfl|rfl|rfl <;> exact absurd lo (by decide))
      (by rcases ok with rfl|rfl|rfl <;> cases l <;> cases b <;> decide)]
  refine ⟨r,r.trans ((ins.regs .x6 (by decide)).trans root).symm,
    (ins.regs .x7 (by decide)).trans mode,?_,?_,?_⟩
  · exact (same 16 (by decide)).trans left
  · exact (congrArg BitVec.toNat (same 24 (by decide))).trans index
  · exact (same 28 (by decide)).trans clear

end Alias29.U2752.LogHeads.Bucket.Site

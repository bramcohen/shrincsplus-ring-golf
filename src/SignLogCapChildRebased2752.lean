import SignLogCapChildAfter2752
import SignLogCapMenuRekey2752

namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
set_option maxHeartbeats 1600000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
variable {s t u w entry : MachineState} {P : Word → Prop} {l : Tree} {p : Place}
  {c : Fin (newCT 0)} {b : Bool} {j : Nat} {x d : Word} {y : RowLabel}

theorem afterPick (call : Insertion P l p c b j y s)
    (pool : Pool P) (cell : LinkCell P d) (ins : Inserted (.owner l) s t d)
    (out : Boundary (.owner l) (raised ((Site.owner l).returned t)) w) :
    Pick (.owner l) w (!b) (j + if b then 0 else 1) := by
  have pick := ins.pick pool cell call.node call.near call.root call.mode call.left call.index call.clear
  refine ⟨out.node,out.ref,out.mode,?_,?_,out.clear⟩
  · have left := pick.left
    unfold TopSeek.field TopSeek.word at left ⊢
    rw [pick.root] at left
    rw [out.node,out.keep _ (by unfold Site.safe; cases l <;> decide) (by cases l <;> decide)]
    exact left
  · rw [out.next,pick.step]
    cases b <;> simp only [ordinal,Bool.not_true,Bool.not_false,if_true,if_false,
      Bool.false_eq_true] <;> omega

theorem afterKeep (call : Insertion P l p c b j y s)
    (pool : Pool P) (cell : LinkCell P d) (ins : Inserted (.owner l) s t d)
    (out : Boundary (.owner l) (raised ((Site.owner l).returned t)) w)
    (z : Word) (lo : 0x101000 ≤ z.toNat) (hi : z.toNat < 0x104000)
    (cursor : z ≠ (Site.owner l).rootAddr+24)
    (frame : z ≠ (Site.owner l).childFrame b) : w.getMem z = s.getMem z := by
  have low := (pool.link cell).1
  exact (out.keep z (by unfold Site.safe; omega) cursor).trans
    (ins.keepChild call.node z (fun e => by rw [e] at hi; omega) frame)

theorem afterEnd (call : Insertion P l p c b j y s) (pool : Pool P)
    (ins : Inserted (.owner l) s t d)
    (out : Boundary (.owner l) (raised ((Site.owner l).returned t)) w) :
    Append.pointer w ((Site.owner l).childFrame b + 4) = s.getReg .x8 + 32 := by
  let z := (Site.owner l).childFrame b
  have frame : t.getReg .x4 = z := (ins.regs .x4 (by decide)).trans call.node
  have bound := (pool.entry _ call.area.root).2.1
  have keep : w.getWord32 (z+4) = (raised ((Site.owner l).returned t)).getWord32 (z+4) := by
    rw [WordMem.getWord32_eq,WordMem.getWord32_eq,out.keep _
      (by unfold z Site.safe; cases l <;> cases b <;> decide)
      (by unfold z; cases l <;> cases b <;> decide)]
  unfold Append.pointer
  rw [keep]
  change (((t.setReg .x16 (t.getReg .x8+32)).setWord32 (t.getReg .x4+4)
    ((t.getReg .x8+32).truncate 32)).getWord32 (z+4)).zeroExtend 64 = _
  rw [frame,WordMem.getWord32_setWord32_same,ins.regs .x8 (by decide)]
  apply BitVec.eq_of_toNat_eq
  have sz : (32 : Word).toNat = 32 := rfl
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth,BitVec.toNat_add_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
variable {s t u w entry : MachineState} {P : Word → Prop} {l : Tree} {p : Place}
  {c : Fin (newCT 0)} {b : Bool} {j : Nat} {x d : Word} {y : RowLabel}

theorem afterItem (call : Insertion P l p c b j y s)
    (pool : Pool P) (cell : LinkCell P d) (ins : Inserted (.owner l) s t d)
    (out : Boundary (.owner l) (raised ((Site.owner l).returned t)) w) (k : Nat) :
    (Site.owner l).itemPtr w b k = (Site.owner l).itemPtr s b k := by
  rw [← ins.item pool cell call.node k]
  unfold itemPtr TopSeek.first
  rw [out.keep _ (by unfold Site.safe; cases l <;> cases b <;> decide)
    (by cases l <;> cases b <;> decide)]

theorem afterCount (call : Insertion P l p c b j y s)
    (pool : Pool P) (cell : LinkCell P d) (ins : Inserted (.owner l) s t d)
    (out : Boundary (.owner l) (raised ((Site.owner l).returned t)) w) :
    Append.pointer w ((Site.owner l).childFrame b + 4) = (Site.owner l).itemPtr w b (j+1) := by
  rw [afterEnd call pool ins out,afterItem call pool cell ins out,call.address,
    itemPtr,itemPtr,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
  rfl
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
variable {s t u w entry : MachineState} {P : Word → Prop} {l : Tree} {p : Place}
  {c : Fin (newCT 0)} {b : Bool} {j : Nat} {x d : Word} {y : RowLabel}

theorem appendFrozen (call : Insertion P l p c b j y s) (pool : Pool P)
    (cell : LinkCell P d) (ins : Inserted (.owner l) s t d) :
    Frozen s (raised ((Site.owner l).returned t)) := by
  have low := (pool.link cell).1
  have high := (pool.link cell).2.1
  intro z hz
  apply ins.keepChild call.node
  · intro eq
    rw [eq] at hz
    omega
  · intro eq
    rw [eq] at hz
    cases l <;> cases b <;> exact absurd hz (by decide)

theorem afterMenu {h : Hash} (call : Insertion P l p c b j y s)
    (pool : Pool P) (cell : LinkCell P d) (ins : Inserted (.owner l) s t d)
    (fixed : Fixed (raised ((Site.owner l).returned t)) w)
    (menu : MenuSame (raised ((Site.owner l).returned t)) w)
    (cache : CacheOK h entry s) (fr : Frozen entry s) (choices : Signer.OwnerMenu.Choices entry) :
    Frozen (rebase entry w) w ∧ CacheOK h (rebase entry w) w ∧
      Signer.OwnerMenu.Choices (rebase entry w) ∧
      (Frozen entry w ↔ w.getMem 0x18f8 = entry.getMem 0x18f8) := by
  have same := (MenuSame.ofFrozen (appendFrozen call pool cell ins)).trans menu
  have ok := (afterFrame call pool cell ins fixed cache).1
  have patch := MenuSame.patch entry w
  exact ⟨(frozen_iff fr).mp same,patch.transport ok,MenuSame.choices choices patch,
    frozen_counter fr same⟩
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
variable {s t u w entry : MachineState} {P : Word → Prop} {l : Tree} {p : Place}
  {c : Fin (newCT 0)} {b : Bool} {j : Nat} {x d : Word} {y : RowLabel}

theorem afterReady {h : Hash} (call : Insertion P l p c b j y s)
    (pool : Pool P) (cell : LinkCell P d) (ins : Inserted (.owner l) s t d)
    (out : Boundary (.owner l) (raised ((Site.owner l).returned t)) w)
    (fixed : Fixed (raised ((Site.owner l).returned t)) w)
    (menu : MenuSame (raised ((Site.owner l).returned t)) w)
    (cache : CacheOK h entry s) (fr : Frozen entry s) (choices : Signer.OwnerMenu.Choices entry) :
    Pick (.owner l) w (!b) (j + if b then 0 else 1) ∧
    Append.pointer w ((Site.owner l).childFrame b + 4) = (Site.owner l).itemPtr w b (j+1) ∧
    Frozen (rebase entry w) w ∧ CacheOK h (rebase entry w) w ∧
    Signer.OwnerMenu.Choices (rebase entry w) ∧
    (∀ i z, Held P s i z → Held P w i z) ∧
    (∀ z : Word, 0x101000 ≤ z.toNat → z.toNat < 0x104000 →
      z ≠ (Site.owner l).rootAddr+24 → z ≠ (Site.owner l).childFrame b →
      w.getMem z = s.getMem z) := by
  obtain ⟨fw,cw,ch,_⟩ := afterMenu call pool cell ins fixed menu cache fr choices
  exact ⟨afterPick call pool cell ins out,afterCount call pool cell ins out,fw,cw,ch,
    (afterFrame call pool cell ins fixed cache).2.2,afterKeep call pool cell ins out⟩
end

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert

import SignLogCapChildAfter2752
import SignLogCapChildPrefix2752

namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 1800000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree Entry)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
variable {s t u w entry : MachineState} {P Q : Word → Prop} {l : Tree} {p : Place}
  {c : Fin (newCT 0)} {b : Bool} {j i n H : Nat} {x d : Word} {y : RowLabel}
  {L : Layout H} {count depth modulus : Nat → Nat} {value : Nat → Nat → RowLabel}

theorem adjacentTag (e : Entry x)
    (ins : Inserted (.owner l) s t (x+28))
    (node : s.getReg .x4 = (Site.owner l).childFrame b) :
    Append.pointer (raised ((Site.owner l).returned t)) (x+24) = Append.pointer s (x+24) := by
  unfold Entry at e
  have off : (24 : Word).toNat = 24 := rfl
  have pos : (alignToDword (x+24)).toNat = x.toNat+24 := by
    rw [alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)]
    omega
  have low : alignToDword (x+24) ≠ alignToDword (t.getReg .x4+4) := by
    rw [ins.regs .x4 (by decide),node]
    have small : (alignToDword ((Site.owner l).childFrame b+4)).toNat < 0x104000 := by
      cases l <;> cases b <;> decide
    intro eq
    rw [eq] at pos
    omega
  have same : (raised ((Site.owner l).returned t)).getMem (alignToDword (x+24)) =
      t.getMem (alignToDword (x+24)) := by
    change ((t.setReg .x16 (t.getReg .x8+32)).setWord32 (t.getReg .x4+4)
      ((t.getReg .x8+32).truncate 32)).getMem _ = _
    exact MachineState.getMem_setMem_ne low
  have link : (28 : Word).toNat = 28 := rfl
  have keep : t.getWord32 (x+24) = s.getWord32 (x+24) := by
    refine Eq.trans (b := (s.setWord32 (x+28) ((s.getReg .x8).truncate 32)).getWord32 (x+24)) ?_ ?_
    · have mem : t.getMem (alignToDword (x+24)) =
          (s.setWord32 (x+28) ((s.getReg .x8).truncate 32)).getMem (alignToDword (x+24)) :=
        congrFun ins.mem _
      rw [WordMem.getWord32_eq,WordMem.getWord32_eq,mem]
    · apply WordMem.getWord32_setWord32_ne
      · rw [BitVec.toNat_add_of_lt (by omega)]; omega
      · rw [BitVec.toNat_add_of_lt (by omega)]; omega
      · intro eq
        have := congrArg BitVec.toNat eq
        rw [BitVec.toNat_add_of_lt (by omega),BitVec.toNat_add_of_lt (by omega)] at this
        omega
  unfold Append.pointer
  rw [← keep,WordMem.getWord32_eq,WordMem.getWord32_eq,same]

theorem sweepTag (ins : Inserted (.owner l) s t d) (pool : Pool P) (cell : LinkCell P d)
    (hx : P x) (node : s.getReg .x4 = (Site.owner l).childFrame b) (data : Record s x y)
    (fixed : Fixed (raised ((Site.owner l).returned t)) w) :
    TopSeek.label w x = TopSeek.label s x := by
  have e := pool.entry x hx
  have same : Append.pointer (raised ((Site.owner l).returned t)) (x+24) =
      Append.pointer s (x+24) := by
    by_cases eq : d = x+28
    · subst d
      exact adjacentTag e ins node
    · exact (ins.newTag pool cell hx eq node data).2
  unfold Entry at e
  have off : (24 : Word).toNat = 24 := rfl
  have hi : 0x104000 ≤ (alignToDword (x+24)).toNat := by
    rw [alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)]
    omega
  have align : x.toNat % 8 = 0 := by omega
  rw [TopSeek.label,TopSeek.label,TopSeek.word_eq_getWord32 align,TopSeek.word_eq_getWord32 align]
  change Append.pointer w (x+24) = Append.pointer s (x+24)
  refine Eq.trans ?_ same
  unfold Append.pointer
  rw [WordMem.getWord32_eq,WordMem.getWord32_eq,fixed _ (.inr (.inr (.inr hi)))]
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
variable {s t u w entry : MachineState} {P Q : Word → Prop} {l : Tree} {p : Place}
  {c : Fin (newCT 0)} {b : Bool} {j i n H : Nat} {x d : Word} {y : RowLabel}
  {L : Layout H} {count depth modulus : Nat → Nat} {value : Nat → Nat → RowLabel}

theorem restrictTreeFrame (keep : TreeFrame P s t) (sub : ∀ z, Q z → P z) :
    TreeFrame Q s t :=
  ⟨keep.outside,fun z hz => keep.first z (sub z hz),fun z hz => keep.second z (sub z hz),
    fun z hz => keep.pair z (sub z hz)⟩

theorem sweepSlot {m : Nat} (slot : SlotData Q s i m x y)
    (ins : Inserted (.owner l) s t d) (pool : Pool P) (cell : LinkCell P d)
    (sub : ∀ z, Q z → P z) (node : s.getReg .x4 = (Site.owner l).childFrame b)
    (fixed : Fixed (raised ((Site.owner l).returned t)) w) : SlotData Q w i m x y := by
  have keep := restrictTreeFrame
    (frameJoin (ins.treeFrame pool cell node) (fixed.framePool pool)) sub
  have hx := slot.held.2.1.root
  refine ⟨frameHeld keep slot.held,?_,?_⟩
  · unfold Record
    rw [keep.first x hx,keep.second x hx]
    exact slot.data
  · rw [sweepTag ins pool cell (sub x hx) node slot.data fixed]
    exact slot.tag

theorem Layout.Filled.sweep (filled : L.Filled count depth modulus value s)
    (ins : Inserted (.owner l) s t d) (cell : LinkCell L.occupiedSpace d)
    (node : s.getReg .x4 = (Site.owner l).childFrame b)
    (fixed : Fixed (raised ((Site.owner l).returned t)) w) :
    L.Filled count depth modulus value w := by
  intro i lo n live
  exact sweepSlot (filled i lo n live) ins L.pool cell L.used_sub node fixed
end

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert

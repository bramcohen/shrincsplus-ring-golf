import Uniform2752JoinInputs
import OwnerLoopInsert2752

/-! A fresh batch insertion cannot change a first-pass link. Even
the TWIN scan writes only at offset 24 of an old slot. The addresses
checked on reuse are at offsets 16 and 20. -/

namespace Alias29.U2752.JoinAction
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopHash (slot start)
open TopBatch (w read small Items)
open TopBatch.Next (Layout)
open HT3.Loop (Bounds Live)
open HT3.Matched (old)
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {g : TopBatch.Next.Layout} {b : Word} {r p m n i j : Nat} {s u t : MachineState}
  {xs : Items} {q : Hash}

theorem links_after (h : Bounds g p m) (v : Live g p m n s xs i j) (le : g.r ≤ n)
    (ins : OwnerLoop.Appended q b r s t n m) : Links g s t := by
  obtain ⟨u,data,_,saved⟩ := ins.prior
  obtain ⟨table,slotEq,sep⟩ := v.table h
  have base := v.cur.ready.ctl.frame
  have frame := (data.regs .x4 (by decide)).trans base
  have cursor := (OwnerLoop.cursors table data).1
  have count := table.count
  have al := h.aligned.2
  have upper := g.array.2
  have bound := g.slots.2
  have low := h.parent.1
  have parent := h.parent.2.2
  have kids := g.frame.2.2
  have startBound := g.children.2
  have frameNat : (s.getReg .x4).toNat = g.f := by rw [base,small (by omega)]
  have slotNat : (slot s).toNat = g.a+32*n := by rw [slotEq,small (by omega)]
  intro k hk off ho
  let z := g.a+32*k+off
  have zBound : z+4 ≤ g.d := by unfold z;omega
  have zAlign : z%4 = 0 := by unfold z;omega
  have same : read t z = read u z := by
    have valid := v.cur.valid.2
    have later : g.d ≤ g.pos xs := Nat.le_add_right _ _
    have keep := saved.keep (w z) (by rw [small (by omega)];exact zAlign)
    rw [cursor,v.cur.ready.position,frame,show w g.f+52 = w (g.f+52) from bv_ofNat_add _ _] at keep
    apply congrArg BitVec.toNat
    apply keep
    · rw [Ne,← BitVec.toNat_inj,small (by omega),small (by omega)]
      omega
    · rw [Ne,← BitVec.toNat_inj,small (by omega),small (by omega)]
      unfold z;omega
  refine same.trans ?_
  have addr : (alignToDword (w z)).toNat = g.a+32*k+16 := by
    rw [alignToDword_toNat,small (by omega)]
    unfold z;omega
  have ne : alignToDword (w z) ≠ s.getReg .x4 := by
    intro eq;rw [eq] at addr;omega
  have away (y : Nat) (hy : y < n) : alignToDword (w z) ≠ old s y + 24 := by
    have pos := table.old hy
    have shift : (old s y+24).toNat = (old s y).toNat + 24 := by
      rw [BitVec.toNat_add_of_lt (by change (old s y).toNat + 24 < 2^64; omega)];rfl
    intro eq;rw [eq,shift] at addr;omega
  rw [TopBatch.read,TopBatch.read,WordMem.getWord32_eq,WordMem.getWord32_eq,
    data.mem _ (.inr (by omega)) ne (.inl (by omega)) away]

theorem Inputs.insert {a : Model g} (inputs : Inputs a s)
    (left : Located g a.left) (right : Located g a.right)
    (h : Bounds g p m) (v : Live g p m n s xs i j) (le : g.r ≤ n)
    (ins : OwnerLoop.Appended q b r s t n m) (kept : OwnerLoop.Kept g s t) : Inputs a t :=
  inputs.move left right (later_of_keep h kept.frame) (links_after h v le ins)

#print axioms links_after
#print axioms Inputs.insert
end Alias29.U2752.JoinAction

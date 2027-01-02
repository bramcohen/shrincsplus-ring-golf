import VerifierAbsorbSave
import VerifierAbsorbFrame

/-! Extend the dense bank by the computed endpoint. Newly inserted
bits cannot affect any pair from the start of the current tier. -/
namespace Alias29.U2752.Verifier.Absorb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open Uniform2753.CountScreen (Row)
open PairWrite (Ends Bank Prefix src dst)
open FoldRound (Node Address)
open PairSelector hiding row
open Pairs (selectorBase Selectors)
set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 950000

structure Returned (s u w : MachineState) (l : Fin 4) (i : Fin 9) (g : Tier) (y : Node) : Prop where
  pc : w.pc = g.pc + 256
  live : FoldRound.live w y
  tree : w.getReg .x14 = BitVec.ofNat 64 (LayerDraw.tree s l).toNat
  ptr : w.getReg .x9 = sel l (i.val+1)
  regs : RegsPreserved scratch u w
  mem : Keeps u w

variable {s u w z : MachineState} {l : Fin 4} {v : Draw.Entry l.val} {g : Tier}
  {i : Fin 9} {ys : Ends} {y : Node}

theorem Tier.need (g : Tier) (l : Fin 4) : PairWrite.need l g.head = index l g.head.val := by
  cases g <;> rfl

theorem advance (a : Live s u l v g i.val ys) (lo : g.head.val ≤ i.val)
    (r : Returned s u w l i g y) (b : Saved w z l i g y) :
    Frame u z l i.val (i.val+1) ∧ Live s z l v g (i.val+1) (put ys (index l i.val) y) := by
  have cap : index l i.val < 22 := by
    have := (Plain.size l).2
    unfold index
    omega
  have low := addr cap (show 0 ≤ 8 by decide)
  have mid := addr cap (show 8 ≤ 8 by decide)
  have inc : index l (i.val+1) = index l i.val + 1 := by unfold index; omega
  have fr : Frame u z l i.val (i.val+1) := by
    refine ⟨r.regs.trans b.regs (by decide) (by decide),?_⟩
    intro p safe outside
    rw [inc] at outside
    have left : p ≠ src (index l i.val) 0 := by intro e; rw [e] at outside; omega
    have right : p ≠ src (index l i.val) 8 := by intro e; rw [e] at outside; omega
    exact (b.mem p left right).trans (r.mem p safe)
  have keep (j d : Nat) (hj : j < index l i.val) (hd : d ≤ 8) :
      z.getMem (src j d) = u.getMem (src j d) := by
    have := addr (hj.trans cap) hd
    exact fr.mem _ (.outside (by omega) (by omega)) (by omega)
  have mask : z.getReg .x24 = Plain.insert (u.getReg .x24) (index l i.val) y := by
    rw [b.mask,r.regs .x24 (by decide)]
  obtain ⟨fit,top,rest⟩ := Plain.mask_insert (by omega) a.mask y
  have controls := a.toControl.keep (fr.records i.isLt) (by
    intro reg h
    apply fr.regs
    simp at h
    rcases h with rfl|rfl|rfl|rfl <;> decide)
  have prev := fr.pairs i.isLt a.pairs
  refine ⟨fr,⟨controls,b.pc,b.pos,(fr.regs .x3 (by decide)).trans a.limit,
    (fr.regs .x21 (by decide)).trans a.slotPtr,(fr.regs .x20 (by decide)).trans a.endpointPtr,
    (b.regs .x9 (by decide)).trans r.ptr,⟨(b.regs .x14 (by decide)).trans r.tree,?_,?_,?_⟩,
    by rw [inc,mask]; exact fit,prior prev (by rw [g.need]; unfold index; omega) y⟩⟩
  · intro j hj
    rw [inc] at hj
    unfold put
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|h
    · rw [if_pos rfl]; exact b.lo
    · rw [if_neg h.ne]; exact (keep _ _ h (by decide)).trans (a.bank.lo j h)
  · intro j hj
    rw [inc] at hj
    unfold put
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|h
    · rw [if_pos rfl]; exact b.mid
    · rw [if_neg h.ne]; exact (keep _ _ h (by decide)).trans (a.bank.mid j h)
  · intro j hj
    rw [inc] at hj
    rw [mask,put]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|h
    · rw [if_pos rfl]; exact top
    · rw [if_neg h.ne]; exact (rest j h).trans (a.bank.bit j h)

end Alias29.U2752.Verifier.Absorb

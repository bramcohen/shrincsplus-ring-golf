import Uniform2752JoinLowerPiece

/-! Installed frame data for physical search. It places no condition
on the tree word, body, nonce data or equality of produced values. -/

namespace Alias29.U2752.JoinSweep.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base addr lists count count_le list_span capacity modulus Fields)
open TopBatch (w read small)
open Uniform2752.JoinHeap Uniform2752.JoinProducer
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (layer)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000


variable {l : Layer} {s t : MachineState} {j i n : Nat}

structure RowFrame (l : Layer) (j : Nat) (s : MachineState) : Prop where
  first : read s (base j) = start l j
  last : read s (base j+4) = start l j+32*delivered s l j
  size : delivered s l j ≤ capacity l j
  limit : read s (base j+8) = start l j+32*capacity l j
  kids : read s (base j+16) = if j < count l/2 then base (2*j) else 0
  parent : read s (base j+20) = base (j/2)
  label : read s (base (j/2)+12) = modulus l (j/2)
  ptr : count l/2 ≤ j → 0x80000 ≤ read s (base j+40) ∧ read s (base j+40)+72 ≤ 0x92000 ∧
    read s (base j+40)%8 = 0
  out : read s (base j+48) = buffer l j
  used : read s (base j+52) = buffer l j
  stop : read s (base j+56) = buffer l j+4*capacity l j

def Rows (l : Layer) (s : MachineState) :=
  ∀ j, 2 ≤ j → j < count l → RowFrame l j s

theorem initial_rows (ready : LowerFrames.Ready l s t) : Rows l t := by
  intro j lo hi
  have h := ready.read j (by omega) hi
  have empty := empty_list h hi
  have zero : delivered t l j = 0 := by rw [delivered,empty.last];simp
  refine ⟨empty.first,by rw [empty.last,zero];rfl,by rw [zero];omega,empty.limit,
    left_read h hi,parent_read h hi,label_read (ready.read _ (by omega) (by omega)),?_,
    empty.out,empty.used,empty.stop⟩
  intro cut
  have range := triple_range cut hi
  have eq := layer_count l
  have lt := leaf_lt (t := layer l) (j := j) (by omega) (by omega)
  rw [tripleBase,small (by omega)] at range
  rw [tip_pointer h cut hi]
  exact ⟨range.1,range.2,by omega⟩

theorem RowFrame.at_capacity (h : RowFrame l j s) (hi : j < count l) (pc : AtSeek s l j) :
    TopSeek.full s = true ↔ delivered s l j = capacity l j := by
  have := count_le l
  have le := h.size
  rw [TopSeek.full,BitVec.ult,heap_field pc.2 (by omega),heap_field pc.2 (by omega),
    h.last,h.limit,Bool.not_eq_true',decide_eq_false_iff_not]
  omega

theorem RowFrame.is_tip (h : RowFrame l j s) (hi : j < count l) (pc : AtSeek s l j) :
    TopSeek.tip s = true ↔ count l/2 ≤ j := by
  have := count_le l
  rw [TopSeek.tip,beq_iff_eq,← BitVec.toNat_inj,heap_field pc.2 (by omega),h.kids]
  change (if j < count l/2 then base (2*j) else 0) = 0 ↔ _
  unfold base
  split <;> omega

theorem RowFrame.fixed (h : RowFrame l j s) (inner : j < count l/2) :
    Fixed s l j (s.getMem (w (base j+32))) :=
  ⟨h.first,h.limit,h.kids.trans (if_pos inner),h.parent,h.label,rfl,h.out,h.used,h.stop⟩

#print axioms initial_rows
#print axioms RowFrame.is_tip
end
end Alias29.U2752.JoinSweep.Physical

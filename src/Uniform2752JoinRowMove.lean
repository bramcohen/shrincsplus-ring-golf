import Uniform2752JoinRowFrame

/-! Preserve all frame bounds under a cursor write, insertion or callback. -/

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


theorem RowFrame.copy (f : RowFrame l j s) (h : FrameCopy l j s t) : RowFrame l j t := by
  have := count_le l
  have := h.bound
  have same := h.same
  have eq : delivered t l j = delivered s l j := by
    rw [delivered,delivered,same _ (by omega) (by omega) ⟨by unfold base;omega,by unfold base;omega⟩]
  refine ⟨?_,?_,by rw [eq];exact f.size,?_,?_,?_,h.label.trans f.label,?_,?_,?_,?_⟩
  all_goals rw [same _ (by omega) (by omega) ⟨by unfold base;omega,by unfold base;omega⟩]
  all_goals first
    | exact f.first
    | rw [eq];exact f.last
    | exact f.limit
    | exact f.kids
    | exact f.parent
    | exact f.ptr
    | exact f.out
    | exact f.used
    | exact f.stop

theorem Rows.retry (rows : Rows l s) (h : Restored s t) : Rows l t :=
  fun j lo hi => (rows j lo hi).copy (h.frame hi)

theorem RowFrame.update (f : RowFrame l j s) (low : 2 ≤ j) (high : j < count l)
    (patch : Patch l j s t) (head : read t (base j) = start l j)
    (len : read t (base j+4) = start l j+32*n) (size : n ≤ capacity l j) :
    RowFrame l j t := by
  have := count_le l
  have first : 0xc0000 ≤ start l j := (list_span high.le).1
  have last := len
  have num : delivered t l j = n := by rw [delivered,last];omega
  have same (x : Nat) (al : x%4 = 0) (small : x+4 ≤ 64)
      (sep : (8 ≤ x ∧ x+4 ≤ 24) ∨ 32 ≤ x) :
      read t (base j+x) = read s (base j+x) := by
    apply patch.keep <;> unfold base <;> first | omega | constructor <;> omega
  exact ⟨head,by rw [num];exact last,by rw [num];exact size,
    (same 8 (by decide) (by decide) (by decide)).trans f.limit,
    (same 16 (by decide) (by decide) (by decide)).trans f.kids,
    (same 20 (by decide) (by decide) (by decide)).trans f.parent,
    (patch.label high (by omega)).trans f.label,
    by rw [same 40 (by decide) (by decide) (by decide)];exact f.ptr,
    (same 48 (by decide) (by decide) (by decide)).trans f.out,
    (same 52 (by decide) (by decide) (by decide)).trans f.used,
    (same 56 (by decide) (by decide) (by decide)).trans f.stop⟩

theorem Rows.update (rows : Rows l s) (hi : i < count l)
    (patch : Patch l i s t)
    (head : 2 ≤ i → read t (base i) = start l i)
    (len : 2 ≤ i → read t (base i+4) = start l i+32*n)
    (size : 2 ≤ i → n ≤ capacity l i) : Rows l t := by
  intro j low high
  have f := rows j low high
  by_cases eq : i = j
  case neg => exact f.copy (patch.copy hi high eq)
  subst i
  exact f.update low high patch (head low) (len low) (size low)

#print axioms Rows.update
#print axioms Rows.retry
end
end Alias29.U2752.JoinSweep.Physical

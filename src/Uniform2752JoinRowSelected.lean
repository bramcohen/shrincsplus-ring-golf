import Uniform2752JoinRowLayout

/-! From a physical frame and the selected slot indices, recover all
preconditions of the one-block internal HASH step. -/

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


open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Focus)
open Signer.Scan.Stores.UpperOffer (Entry)

theorem RowFrame.entry (h : RowFrame l j s) (hi : j < count l) {x : Word}
    (pos : ∃ k < delivered s l j, x.toNat = start l j + 32*k) : Entry x := by
  obtain ⟨k,lt,e⟩ := pos
  have low : 0xc0000 ≤ start l j := (list_span hi.le).1
  have bound := room hi
  have size := h.size
  have al := start_align hi
  unfold buffer at bound
  unfold Entry
  omega

theorem RowFrame.internal (h : RowFrame l j s) (lo : 2 ≤ j) (hi : j < count l)
    (cur : Focus s j) (inner : j < count l/2)
    (free : delivered s l j < capacity l j)
    (left : Entry (s.getReg .x17)) (right : Entry (s.getReg .x18)) :
    TopHash.PairReady s ∧ HT3.Matched.Table s (delivered s l j) (modulus l (j/2)) := by
  have ctl := (h.fixed inner).at_frame cur.frame cur.root rfl cur.ports lo hi rfl
  obtain ⟨first,num⟩ := h.pointers cur hi
  rw [first] at num
  have ready := ctl.ready num.symm free
  have valid (x : Word) (e : Entry x) : TopHash.Span x 16 := by
    unfold Entry at e
    refine ⟨by omega,?_,by omega⟩
    change x.toNat+16 ≤ 2^24
    omega
  exact ⟨⟨cur.ports,ctl.ne,ctl.frame,valid _ left,valid _ right⟩,ready.table⟩

theorem Rows.selected (rows : Rows l s) (lo : 2 ≤ j) (kids : 2*j+1 < count l)
    (cur : Focus s j) (free : delivered s l j < capacity l j)
    (left : ∃ k < delivered s l (2*j), (s.getReg .x17).toNat = start l (2*j) + 32*k)
    (right : ∃ k < delivered s l (2*j+1), (s.getReg .x18).toNat = start l (2*j+1) + 32*k) :
    TopHash.PairReady s ∧ HT3.Matched.Table s (delivered s l j) (modulus l (j/2)) :=
  (rows j lo (by omega)).internal lo (by omega) cur (by omega) free
    ((rows (2*j) (by omega) (by omega)).entry (by omega) left)
    ((rows _ (by omega) kids).entry kids right)

#print axioms Rows.selected
end
end Alias29.U2752.JoinSweep.Physical

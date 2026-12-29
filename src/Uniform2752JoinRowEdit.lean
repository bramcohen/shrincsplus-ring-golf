import Uniform2752JoinRowSent
import Uniform2752JoinRowExit

/-! An aligned cursor write preserves every list length and every link. -/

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

open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Focus AnyAdded)
open JoinPick (changes)

open Signer.Scan.Attached.Route.LowerCall.Physical (Graph Point bump)
open Signer.Scan.Attached.Route.LowerCall.Tip (blocks)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Same step_any)
open LowerFrames (seekPC)
open Signer.Scan.RingRows (Run)
open TopSeek (loc)

open Signer.Scan.Attached.Route.LowerCall (Again)
open JoinBand (Band)
open JoinLoop (Updated fieldNat)
variable {q : Hash} {u : MachineState} {m a p : Nat}

structure Edit (l : Layer) (i : Nat) (s t : MachineState) : Prop where
  regs : RegsPreserved (.x26 :: changes) s t
  patch : Patch l i s t
  same : ∀ j, j < count l → delivered t l j = delivered s l j
  state : State l t

structure LocalEdit (l : Layer) (i : Nat) (s t : MachineState) : Prop where
  regs : RegsPreserved (.x26 :: changes) s t
  patch : Patch l i s t
  same : ∀ j, j < count l → delivered t l j = delivered s l j
  active : 2 ≤ i → RowFrame l i s → RowFrame l i t
  graph : Graph l (delivered t l) t

theorem edit_frame (g : Graph l (delivered s l) s) (hi : i < count l)
    (reg : s.getReg .x4 = w (base i)) (write : Updated s t a p) : LocalEdit l i s t := by
  have := count_le l
  have addr : (s.getReg .x4).toNat = base i := by rw [reg,small (by unfold base;omega)]
  have pos : (TopSeek.stateAddr s).toNat = base i+24 := by
    rw [TopSeek.stateAddr,BitVec.toNat_add_of_lt
      (by change (s.getReg .x4).toNat+24 < 2^64;unfold base at addr;omega),addr]
    rfl
  have st := (JoinPick.of_update (d := start l i) (cap := capacity l i) write
    (by unfold base at addr;omega) (by rw [reg];exact heap_span (by omega))).1
  have patch := Patch.of_stable hi reg st
  have head (j : Nat) (bound : j < count l) (x : Nat) (low : x ≤ 4) :
      read t (base j+x) = read s (base j+x) := by
    have eq : (alignToDword (w (base j+x))).toNat = base j := by
      rw [alignToDword_toNat,small (by unfold base;omega)]
      unfold base;omega
    rw [TopBatch.read,TopBatch.read,WordMem.getWord32_eq,WordMem.getWord32_eq,
      write.keep _ (by intro e;rw [e] at eq;unfold base at pos eq;omega)]
  have same (j : Nat) (bound : j < count l) : delivered t l j = delivered s l j := by
    rw [delivered,delivered,head j bound 4 (by decide)]
  refine ⟨fun r hr => st.regs r (fun e => hr (List.mem_cons_of_mem _ e)),patch,same,?_,?_⟩
  · intro lo row
    exact row.update lo hi patch ((head i hi 0 (by decide)).trans row.first)
      ((head i hi 4 (by decide)).trans row.last) row.size
  · apply graph_counts (a := delivered s l) _ (fun j _ b => (same j b).symm)
    apply g.move
    intro z low
    apply write.keep
    intro e
    rw [e,pos] at low
    unfold base at low
    omega

theorem State.edit (h : State l s) (hi : i < count l)
    (reg : s.getReg .x4 = w (base i)) (write : Updated s t a p)
    (seen : Seen s l i (drawsAt t i)) (park : parked l t i) :
    Edit l i s t := by
  have e := edit_frame h.graph hi reg write
  refine ⟨e.regs,e.patch,e.same,?_,h.cursors.change hi e.patch
    (fun j _ b => (e.same j b).ge) (fun _ => ⟨seen,park⟩),e.graph⟩
  intro j lo bound
  by_cases eq : i = j
  · subst j;exact e.active lo (h.rows _ lo bound)
  exact (h.rows _ lo bound).copy (e.patch.copy hi bound eq)

#print axioms State.edit
end
end Alias29.U2752.JoinSweep.Physical

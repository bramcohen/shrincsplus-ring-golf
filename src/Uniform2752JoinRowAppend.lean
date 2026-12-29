import Uniform2752JoinRowInsert
import Uniform2752JoinReserve
import Uniform2752JoinFixedAfter

/-! Every physical append consumes exactly one row slot and its HASH allowance. -/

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

open Signer.Scan.Attached.Route.LowerCall.Tip (blocks)

theorem Write.patch (h : Write s t) (hi : i < count l) (cur : Focus s i)
    (row : RowFrame l i s) (free : delivered s l i < capacity l i) : Patch l i s t := by
  refine ⟨h.tree,?_⟩
  intro z valid lo away sep
  have := count_le l
  have := start_align hi
  have a0 : base i%8 = 0 := by unfold base;omega
  have baseEq := cur.address hi
  obtain ⟨first,num⟩ := row.pointers cur hi
  have addr : (alignToDword (w z)).toNat = z-z%8 := by
    rw [alignToDword_toNat,small (by have := valid.2;omega)]
  have := valid.1
  have old : t.getMem (alignToDword (w z)) = s.getMem (alignToDword (w z)) := by
    apply h.keep
    · omega
    · intro e;rw [e] at addr;omega
    · omega
  rw [TopBatch.read,TopBatch.read,WordMem.getWord32_eq,WordMem.getWord32_eq,old]

structure Appended (l : Layer) (i : Nat) (s t : MachineState) : Prop where
  patch : Patch l i s t
  rows : Rows l t
  added : delivered t l i = delivered s l i + 1
  same : ∀ j, 1 ≤ j → j < count l → i ≠ j → delivered t l j = delivered s l j
  debit : (if count l/2 ≤ i then blocks l else 1) + reserve l t = reserve l s

theorem Write.active (h : Write s t) (lo : 2 ≤ i) (hi : i < count l)
    (cur : Focus s i) (row : RowFrame l i s) (free : delivered s l i < capacity l i) :
    RowFrame l i t ∧ delivered t l i = delivered s l i + 1 := by
  have := count_le l
  have p := h.patch hi cur row free
  have first := (first_same hi cur.frame h.frame h.first).trans row.first
  have addr : (t.getReg .x4).toNat = base i := by rw [h.frame];exact cur.address hi
  have al : (t.getReg .x4).toNat%8 = 0 := by rw [addr];unfold base;omega
  have e := JoinBand.high t _ al
  rw [addr] at e
  obtain ⟨b,num⟩ := row.pointers cur hi
  have last := h.last
  rw [TopHash.slot,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)] at last
  have len : read t (base i+4) = start l i + 32*(delivered s l i+1) := by
    rw [e,last,← num,b];omega
  have added : delivered t l i = delivered s l i + 1 := by rw [delivered,len];omega
  exact ⟨row.update lo hi p first len free,added⟩

theorem Write.append (h : Write s t) (lo : 2 ≤ i) (hi : i < count l)
    (cur : Focus s i) (rows : Rows l s) (free : delivered s l i < capacity l i) :
    Appended l i s t := by
  have := count_le l
  have row := rows i lo hi
  have p := h.patch hi cur row free
  obtain ⟨active,added⟩ := h.active lo hi cur row free
  have same (j : Nat) (_ : 1 ≤ j) (hj : j < count l) (ne : i ≠ j) :
      delivered t l j = delivered s l j := by
    rw [delivered,delivered,p.frames hi hj ne _ (by omega) (by omega)
      ⟨by unfold base;omega,by unfold base;omega⟩]
  refine ⟨p,?_,added,same,reserve_append lo hi free added (fun j low => same j (by omega))⟩
  intro j low high
  by_cases eq : i = j
  · subst j
    exact active
  exact (rows j low high).copy (p.copy hi high eq)

#print axioms Write.append
end
end Alias29.U2752.JoinSweep.Physical

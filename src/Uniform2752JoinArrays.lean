import Uniform2752JoinCompare
import Uniform2752JoinFilter

/-! Supply the two input-array invariants from the physical child outputs.
The array is in batch order, while labels are indexed by stored slot. -/

namespace Alias29.U2752.JoinAction
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinClean (Value pack agree)
open Uniform2752.JoinStore Uniform2752.JoinBatch
open JoinRecover (Child)
open TopBatch (Items Output read)
open TopBatch.Next (Layout Cursor Action)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 11000

local instance bodyEq : DecidableEq Body := Classical.typeDecidableEq _

def slots (c : Child) := cells c.first c.batch

structure ChildOutput (s : MachineState) (d : Nat) (c : Child) (m : Nat) : Prop where
  data : TopBatch.Output s d (addresses c.start c.first c.batch)
  labels : ∀ k (hk : k < (slots c).length),
    read s (c.start+32*k+24) = (c.value (slots c)[k]).val % 2^120 % m

variable {s : MachineState} {d m i j k : Nat} {l r : Child} {g : TopBatch.Next.Layout}
  {A U : List Body} {xs ys : Items} {value : Body → Value}

theorem addresses_eq (c : Child) :
    addresses c.start c.first c.batch = c.batch.map c.ref := by
  rw [addresses,refs,List.map_map]
  rfl

private theorem from_slot {X : Type} [DecidableEq X] {a : Nat} {g : X → Value}
    {C : List X} {x : X} (h : ∀ k (hk : k < C.length),
      read s (a+32*k+24) = (g C[k]).val % 2^120 % m) (mem : x ∈ C) :
    read s (a+32*C.idxOf x+24) = (g x).val % 2^120 % m := by
  have pos := List.idxOf_lt_length_iff.mpr mem
  have eq := h _ pos
  rw [List.getElem_idxOf pos] at eq
  exact eq

theorem ChildOutput.array (h : ChildOutput s d l m) :
    ArrayAt s (fun i => d+4*i) l m := by
  intro i hi
  have lt : i < l.batch.length := by simpa only [values,List.length_map] using hi
  have member := List.getElem_mem lt
  have out := h.data
  rw [addresses_eq] at out
  have ptr := JoinFilter.lookup out i (by rw [List.length_map];exact lt)
  rw [List.getElem_map] at ptr
  have v : (values l)[i] = l.value l.batch[i] := by simp only [values,List.getElem_map]
  refine ⟨⟨_,member,v,ptr⟩,?_⟩
  have mem : l.batch[i] ∈ slots l := mem_cells.mpr (List.mem_append_right _ member)
  rw [ptr,v]
  exact from_slot (g := l.value) h.labels mem

theorem physical (a : Aligned g (values l) (values r) (agree m) pack value A)
    (c : Cursor g s xs i j)
    (left : ChildOutput s g.l l m) (right : ChildOutput s g.q r m)
    (old : Old g s l r A)
    (h : At (values l) (values r) (agree m) pack g.cap i j U)
    (points : Points g.a A U xs) (action : Action g s xs i j ys k) :
    Effect g (values l) (values r) (agree m) pack value A U i j xs ys :=
  turn a c (comparisons c left.array right.array old) h points action

#print axioms ChildOutput.array
#print axioms physical
end
end Alias29.U2752.JoinAction

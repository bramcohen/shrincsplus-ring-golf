import Uniform2752JoinRowAppend
import Uniform2752JoinPhysicalTip

/-! Relate the updated physical list lengths to the stored child pointers.
The scan leaves the cursor written by the row search unchanged. -/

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

theorem graph_counts {a b : Nat → Nat} (g : Graph l a s)
    (eq : ∀ j, 2 ≤ j → j < count l → a j = b j) : Graph l b s := by
  constructor
  · intro j lo hi
    rw [← eq j lo hi]
    exact g.bound j lo hi
  · intro j lo hi x p
    rw [Point,← eq j lo (by omega)] at p
    obtain ⟨left,right⟩ := g.edges j lo hi x p
    exact ⟨left.mono (eq _ (by omega) (by omega)).le,
      right.mono (eq _ (by omega) hi).le⟩

theorem Appended.graph (a : Appended l i s t) (g : Graph l (bump (delivered s l) i) t) :
    Graph l (delivered t l) t := by
  apply graph_counts g
  intro j lo hi
  unfold bump
  split
  · subst j;exact a.added.symm
  · exact (a.same j (by omega) hi (by omega)).symm

theorem Write.keeps_cursor (h : Write s t) (hi : i < count l)
    (cur : Focus s i) (row : RowFrame l i s) :
    stepAt t i = stepAt s i ∧ cursorAt t i = cursorAt s i := by
  have := count_le l
  have first := (row.pointers cur hi).1
  have low : 0xc0000 ≤ start l i := (list_span hi.le).1
  have frame := cur.address hi
  have same (z : Nat) (x : base i+24 ≤ z) (y : z ≤ base i+28) :
      read t z = read s z := by
    have addr : (alignToDword (w z)).toNat = z-z%8 := by
      rw [alignToDword_toNat,small (by unfold base at *;omega)]
    have old : t.getMem (alignToDword (w z)) = s.getMem (alignToDword (w z)) := by
      apply h.keep
      · unfold base at *;omega
      · intro e;rw [e] at addr;omega
      · left;unfold base at *;omega
    rw [TopBatch.read,TopBatch.read,WordMem.getWord32_eq,WordMem.getWord32_eq,old]
  have step : stepAt t i = stepAt s i := same _ (by omega) (by omega)
  have ptr : cursorAt t i = cursorAt s i := same _ (by omega) (by omega)
  exact ⟨step,ptr⟩

theorem Write.cursors (h : Write s t) (lo : 2 ≤ i) (hi : i < count l)
    (cur : Focus s i) (row : RowFrame l i s) (a : Appended l i s t)
    (c : Cursors l s) : Cursors l t := by
  apply c.change hi a.patch
  · intro j low high
    by_cases eq : i = j
    · subst j;rw [a.added];omega
    · exact (a.same j (by omega) high eq).ge
  intro kids
  obtain ⟨step,ptr⟩ := h.keeps_cursor hi cur row
  rw [drawsAt,parked,step,ptr]
  exact ⟨c.seen i (by omega) kids,c.saved i (by omega) kids⟩

#print axioms Appended.graph
#print axioms Write.cursors
end
end Alias29.U2752.JoinSweep.Physical

import Uniform2752JoinBatchRows

/-! Replacing one row preserves all other links. Only the new row
needs a local check of the two child addresses. -/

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

open Signer.Scan.Attached.Route.LowerCall.Batch (Listed Grid)
open Uniform2752.Digest (Place)
variable {init : MachineState} {xs ys : List Nat}


theorem current_frame (z : Live l init) (cur : Cursor l init i s) (lo : 2 ≤ i)
    (hi : i < count l) : RowFrame l i s ∧ delivered s l i = delivered init l i := by
  have := count_le l
  have band : Band init s (base i) (base i+64) :=
    fun x a b => cur.frames x (by unfold base at *;omega) (by unfold base at *;omega)
  refine ⟨(z.state.rows i lo hi).copy ⟨hi,band,?_,cur.tree⟩,?_⟩
  · apply cur.frames <;> unfold base <;> first | omega | constructor <;> omega
  · rw [delivered,delivered,band _ (by omega) (by omega)
      ⟨by unfold base;omega,by unfold base;omega⟩]

theorem other_count (step : Move l i s t) (hi : i < count l) (hj : j < count l)
    (ne : i ≠ j) : delivered t l j = delivered s l j := by
  have := count_le l
  have low : 0xc0000 ≤ start l i := (list_span hi.le).1
  rw [delivered,delivered,step.outside _ ⟨by unfold base;omega,by unfold base;omega⟩
    (.inr (by unfold base;omega)) (by unfold base;omega) (.inl (by unfold base;omega))]

def Links (l : Layer) (i : Nat) (s : MachineState) :=
  2*i+1 < count l → ∀ x, Point l (delivered s l) i x →
    Point l (delivered s l) (2*i) (Signer.Scan.Lower.children s x).1 ∧
    Point l (delivered s l) (2*i+1) (Signer.Scan.Lower.children s x).2

theorem replace_row (g : Graph l (delivered s l) s) (step : Move l i s t)
    (hi : i < count l) (grow : delivered s l i ≤ delivered t l i)
    (size : delivered t l i ≤ 2*capacity l i) (links : Links l i t) :
    Graph l (delivered t l) t := by
  have mono (j : Nat) (hj : j < count l) : delivered s l j ≤ delivered t l j := by
    by_cases e : i = j
    · subst j;exact grow
    exact (other_count step hi hj e).ge
  refine ⟨?_,?_⟩
  · intro j lo hj
    by_cases e : i = j
    · subst j;exact size
    rw [other_count step hi hj e]
    exact g.bound j lo hj
  intro j lo kids x slot
  by_cases e : i = j
  · subst j;exact links kids x slot
  have hj : j < count l := by omega
  have old := slot.mono (other_count step hi hj e).le
  obtain ⟨left,right⟩ := g.edges j lo kids x old
  have lim := g.bound j lo hj
  obtain ⟨k,hk,_,addr⟩ := old.addr hj lim
  have low : 0xc0000 ≤ start l j := (list_span hj.le).1
  have := count_le l
  have sep : buffer l j ≤ start l i ∨ buffer l i+8*capacity l i ≤ start l j := by
    rcases Nat.lt_or_gt_of_ne e with a|a
    · exact .inr (separation a hj)
    have := separation a hi
    omega
  have data : Band s t (start l j) (buffer l j) :=
    step.outside.band (by omega) (.inr (by unfold base;omega)) sep
  have := start_align hj
  have := room hj
  have eq := data.word (by omega) (x+16) (by omega) (by omega) (by unfold buffer;omega)
  simp only [Signer.Scan.Lower.children,eq]
  exact ⟨left.mono (mono _ (by omega)),right.mono (mono _ kids)⟩

#print axioms replace_row
end
end Alias29.U2752.JoinSweep.Physical

import Uniform2752JoinRowLive
import Uniform2752JoinReserveLaunch

/-! Facts about each completed row needed by its parent. The filtered
pointer array can be shorter than the physical list of hash outputs. -/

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

structure Published (l : Layer) (j : Nat) (init s : MachineState) (r : Nat)
    (xs : List Nat) : Prop where
  first : read s (base j) = start l j
  saved : read s (base j+44) = start l j + 32*r
  grows : delivered init l j ≤ r
  cap : r ≤ capacity l j
  issued : r ≤ delivered s l j
  lower : read s (base j+48) = buffer l j
  upper : read s (base j+52) = buffer l j + 4*xs.length
  size : xs.length ≤ capacity l j
  data : TopBatch.Output s (buffer l j) xs
  ptr : ∀ v ∈ xs, Point l (delivered s l) j (w v)

structure Finished (l : Layer) (init : MachineState) (i : Nat) (s : MachineState) : Prop where
  graph : Graph l (delivered s l) s
  suffix : ∀ j, i < j → j < count l → ∃ r xs, Published l j init s r xs

theorem Published.listed (r : Published l j init s n xs) (lo : 2 ≤ j) (hi : j < count l)
    (g : Graph l (delivered s l) s) : Listed s (buffer l j) xs := by
  have size := r.size
  have first : 0xc0000 ≤ start l j := (list_span hi.le).1
  have al := start_align hi
  have space := room hi
  refine ⟨by unfold buffer;omega,by unfold buffer;omega,by omega,r.data,?_⟩
  exact fun x hx => (r.ptr x hx).entry hi (g.bound j lo hi)

theorem copy_output {d : Nat} (out : TopBatch.Output s d xs)
    (al : d%4 = 0) (hi : d+4*xs.length ≤ 2^24)
    (h : Band s t d (d+4*xs.length)) : TopBatch.Output t d xs := by
  induction xs generalizing d with
  | nil => trivial
  | cons u us ih =>
    rw [List.length_cons] at h hi
    refine ⟨(h d le_rfl (by omega) ⟨al,by omega⟩).trans out.1,
      ih out.2 (by omega) (by omega) ?_⟩
    intro z lo up valid
    exact h z (by omega) (by omega) valid

theorem Published.outside (r : Published l j init s n xs)
    (step : JoinNode.Outside s t (base i) (start l i) (buffer l i+8*capacity l i))
    (lt : i < j) (hi : j < count l) : Published l j init t n xs := by
  have := count_le l
  have lo : 0xc0000 ≤ start l i := (list_span (lt.trans hi).le).1
  have al := start_align hi
  have size := r.size
  have top := room hi
  have sep := separation lt hi
  have f : Band s t (base j) (base j+64) :=
    step.band (by unfold base;omega) (.inr (by unfold base;omega))
      (.inl (by unfold base;omega))
  have d : Band s t (buffer l j) (buffer l j+4*xs.length) :=
    step.band (by unfold buffer at *;omega) (.inr (by unfold buffer base at *;omega))
      (.inr (by unfold buffer at *;omega))
  have eq : delivered t l j = delivered s l j := by
    rw [delivered,delivered,f _ (by omega) (by omega) ⟨by unfold base;omega,by unfold base;omega⟩]
  refine ⟨?_,?_,r.grows,r.cap,by rw [eq];exact r.issued,?_,?_,size,
    copy_output r.data (by unfold buffer;omega) (by omega) d,?_⟩
  · exact (f _ (by omega) (by omega) ⟨by unfold base;omega,by unfold base;omega⟩).trans r.first
  · exact (f _ (by omega) (by omega) ⟨by unfold base;omega,by unfold base;omega⟩).trans r.saved
  · exact (f _ (by omega) (by omega) ⟨by unfold base;omega,by unfold base;omega⟩).trans r.lower
  · exact (f _ (by omega) (by omega) ⟨by unfold base;omega,by unfold base;omega⟩).trans r.upper
  · exact fun x hx => (r.ptr _ hx).mono eq.ge

theorem Published.later (r : Published l j init s n xs) (step : Move l i s t)
    (lt : i < j) (hi : j < count l) : Published l j init t n xs :=
  r.outside step.outside lt hi

theorem Finished.push (h : Finished l init i s) (lo : 2 ≤ i) (step : Move l i s t)
    (g : Graph l (delivered t l) t) (out : Published l i init t n xs) :
    Finished l init (i-1) t := by
  refine ⟨g,?_⟩
  intro j gt hi
  by_cases eq : i = j
  · subst j;exact ⟨n,xs,out⟩
  obtain ⟨m,ys,r⟩ := h.suffix j (by omega) hi
  exact ⟨m,ys,r.later step (by omega) hi⟩

#print axioms Finished.push
end
end Alias29.U2752.JoinSweep.Physical

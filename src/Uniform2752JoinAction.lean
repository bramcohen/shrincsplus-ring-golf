import Uniform2752JoinBatchPoints
import TopBatchNextStep
import HT3LoopRefresh2752

/-! A turn at right_out. The label comparison and pointer comparisons
supply the two local hypotheses. A miss commits the next pointer only
after the fresh HASH and refresh, whereas reuse needs no HASH. -/

namespace Alias29.U2752.JoinAction
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinBatch Uniform2752.JoinStore
open TopBatch (Items)
open TopBatch.Next (Action Layout Cursor extend)
open HT3.Loop (refresh refresh_pointers)
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8500

variable {V X W : Type} [Inhabited V] [DecidableEq X]
  {L R : List V} {agree : V → V → Bool} {pack : V → V → X} {value : X → W}
  {A U : List X} {g : TopBatch.Next.Layout} {i j k : Nat} {s : MachineState} {xs ys : Items}

structure Aligned (g : TopBatch.Next.Layout) (L R : List V) (agree : V → V → Bool) (pack : V → V → X)
    (value : X → W) (A : List X) : Prop where
  rows : g.m = L.length
  cols : g.n = R.length
  prior : g.r = A.length
  safe : Safe value A (goal L R agree pack g.cap)

/-- All comparisons are at the current input pair. No assertion about
the query registers is needed at the end of a row. -/
structure Compare (g : TopBatch.Next.Layout) (s : MachineState) (L R : List V)
    (agree : V → V → Bool) (pack : V → V → X) (A : List X) (i j : Nat) : Prop where
  test : ∀ (li : i < L.length) (rj : j < R.length),
    TopCombine.label s .x29 = TopCombine.label s .x31 ↔ agree L[i] R[j] = true
  lookup : ∀ (li : i < L.length) (rj : j < R.length) {u},
    TopBatch.Next.Query g s u i j → ∀ z (hz : z < A.length),
      TopCombine.agrees u (TopCombine.slot u z) ↔ A[z] = pack L[i] R[j]

inductive Effect (g : TopBatch.Next.Layout) (L R : List V) (agree : V → V → Bool) (pack : V → V → X)
    (value : X → W) (A U : List X) (i j : Nat) (xs : Items) : Items → Prop where
  | last (done : U = goal L R agree pack g.cap) :
      Effect g L R agree pack value A U i j xs xs
  | reset (next : At L R agree pack g.cap (i+1) 0 U) :
      Effect g L R agree pack value A U i j xs xs
  | skip (next : At L R agree pack g.cap i (j+1) U) :
      Effect g L R agree pack value A U i j xs xs
  | reuse {ys : Items} (li : i < L.length) (rj : j < R.length)
      (next : At L R agree pack g.cap i (j+1) (U ++ [pack L[i] R[j]]))
      (keep : cells A (U ++ [pack L[i] R[j]]) = cells A U)
      (output : Points g.a A (U ++ [pack L[i] R[j]]) ys) :
      Effect g L R agree pack value A U i j xs ys
  | issue (li : i < L.length) (rj : j < R.length)
      (next : At L R agree pack g.cap i (j+1) (U ++ [pack L[i] R[j]]))
      (miss : pack L[i] R[j] ∉ A)
      (allocate : cells A (U ++ [pack L[i] R[j]]) = cells A U ++ [pack L[i] R[j]])
      (unique : ((cells A U ++ [pack L[i] R[j]]).map value).Nodup)
      (output : ∀ t, Points g.a A (U ++ [pack L[i] R[j]])
        (refresh t xs (g.a+32*(cells A U).length))) :
      Effect g L R agree pack value A U i j xs xs

theorem turn (a : Aligned g L R agree pack value A) (c : Cursor g s xs i j)
    (matchesHere : Compare g s L R agree pack A i j)
    (h : At L R agree pack g.cap i j U) (points : Points g.a A U xs)
    (action : Action g s xs i j ys k) :
    Effect g L R agree pack value A U i j xs ys := by
  have li : i < L.length := a.rows ▸ c.row
  have room : U.length < g.cap := points.length ▸ c.room
  cases action with
  | last stop endList => exact .last (h.last (stop.trans a.cols) (endList.trans a.rows))
  | reset stop more => exact .reset (h.reset (stop.trans a.cols) (a.rows ▸ more))
  | skip live ne =>
    have rj : j < R.length := a.cols ▸ live
    exact .skip (h.skip li rj (Bool.eq_false_iff.mpr (fun yes => ne ((matchesHere.test li rj).mpr yes))))
  | reuse live query lt _ hit =>
    have rj : j < R.length := a.cols ▸ live
    have next := h.take li rj ((matchesHere.test li rj).mp query.equal) room
    have old := (matchesHere.lookup li rj query _ (a.prior ▸ lt)).mp hit
    refine .reuse li rj next ?_ ?_
    · exact ((a.safe.step next.prefix).2.resolve_right
        (fun fresh => fresh.1 (old ▸ List.getElem_mem (a.prior ▸ lt)))).2
    · exact (points.reuse a.safe next.prefix (a.prior ▸ lt) old
        (by simp [extend,TopBatch.singleton])).1
  | issue live query none =>
    have rj : j < R.length := a.cols ▸ live
    have next := h.take li rj ((matchesHere.test li rj).mp query.equal) room
    have miss : pack L[i] R[j] ∉ A := by
      intro mem
      obtain ⟨k,lt,eq⟩ := List.getElem_of_mem mem
      exact (none k (a.prior.symm ▸ lt)).2 ((matchesHere.lookup li rj query k lt).mpr eq)
    have fresh (t : MachineState) := points.insert a.safe next.prefix miss
      (refresh_pointers t xs (g.a+32*(cells A U).length))
    exact .issue li rj next miss (fresh s).2.1 (fresh s).2.2 (fun t => (fresh t).1)

#print axioms turn
end Alias29.U2752.JoinAction

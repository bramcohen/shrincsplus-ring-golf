import Uniform2752JoinInstalled
import Uniform2752JoinProduce

/-! Identify the first list reached by the real lower seek loop with
the first component of the same replay model used by right_out. -/

namespace Alias29.U2752.JoinNode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap Uniform2752.JoinReplay
open Uniform2752.JoinClean (scan)
open Uniform2752.JoinReuse (Pair)
open Uniform2752.Trees (Shape)
open TopBatch.Next (Layout)
open JoinPick (Job Installed packets Stable Linked)
open TopSeek (loc)
open Signer.Scan.RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

variable {T : Tree} {f : Tree.Prepare} {q : Hash} {j m n k u v : Nat}
  {l r : Shape} {g : TopBatch.Next.Layout} {s : MachineState} {b : Word} {out : List Pair}

theorem Match.first (h : Match g T f (JoinWrite.table q) j m n l r) (u v : Nat) :
    packets (h.node.left.output u) (h.node.right.output v) m g.cap =
      (h.node.output g.a).first := by
  change _ = ((scan T f).run (JoinWrite.table q) j (.join m n g.cap l r)).first
  rw [Rules.run]
  rfl

def Match.job (h : Match g T f (JoinWrite.table q) j m n l r) (u v k : Nat)
    (inner : j < leaves T.layer) : Job q where
  tree := T
  prep := f
  index := j
  inner := inner
  l := h.node.left.output u
  r := h.node.right.output v
  m := m
  d := g.a
  cap := g.cap
  k := k
  clean := by
    rw [h.first u v]
    exact h.node.unique.1

theorem Match.finish (h : Match g T f (JoinWrite.table q) j m n l r)
    (inner : j < leaves T.layer) (site : LowerSeek.Site b) (pc : s.pc = b)
    (init : Installed (h.job u v k inner) s)
    (state : (h.job u v k inner).atSeek s out) :
    ∃ t, Run q s t (g.r-out.length) ∧ Stable s t g.a g.cap ∧
      Installed (h.job u v k inner) t ∧ t.pc = loc b (LowerSeek.matchedIndex b+60) ∧
      Linked t g.a k (h.node.left.output u) (h.node.right.output v)
        (h.node.output g.a).value (h.node.output g.a).first ∧
      (TopHash.slot t).toNat = g.a+32*g.r ∧ out.length ≤ g.r := by
  obtain ⟨t,path,stable,live,next,data,count,le⟩ := init.finish site pc state
  have eq : (h.job u v k inner).list = (h.node.output g.a).first := h.first u v
  have len : (h.job u v k inner).list.length = g.r := by rw [eq];exact h.prior.symm
  rw [len] at path count le
  rw [eq] at data
  exact ⟨t,path,stable,live,next,data,count,le⟩

#print axioms Match.finish
end
end Alias29.U2752.JoinNode

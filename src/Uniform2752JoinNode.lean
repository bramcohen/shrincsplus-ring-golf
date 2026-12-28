import Uniform2752JoinProgress

/-! Instantiate the lower replay model directly with the producer's
logical reads. The two child layouts have independent starts. -/

namespace Alias29.U2752.JoinNode
open Uniform2752.JoinProducer Uniform2752.JoinReplay Uniform2752.JoinClean
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinStore Uniform2752.JoinBatch
open Uniform2752.Trees (Shape)
open JoinRecover (Child)
open JoinAction (Model values)
open TopBatch.Next (Layout)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

local instance nodeEq : DecidableEq Body := Classical.typeDecidableEq _

variable {T : Tree} {f : Tree.Prepare} {z : G} {j m n : Nat} {l r : Shape} {g : TopBatch.Next.Layout}

structure Node (T : Tree) (f : Tree.Prepare) (z : G) (j : Nat) (s : Shape) : Prop where
  clear : Clear T f z j s
  unique : Unique T f z j s
  below : NoTwins T f z j s

def Node.output {s : Shape} (h : Node T f z j s) (base : Nat) : Child :=
  let result := (scan T f).run z j s
  ⟨base,result.first,result.batch,(scan T f).read z j,of_scan h.clear h.unique⟩

variable {cap : Nat}

theorem Node.left (h : Node T f z j (.join m n cap l r)) : Node T f z (2*j) l := by
  have ht := h.below
  rw [NoTwins] at ht
  exact ⟨ht.1.1,ht.1.2,ht.2.2.1⟩

theorem Node.right (h : Node T f z j (.join m n cap l r)) : Node T f z (2*j+1) r := by
  have ht := h.below
  rw [NoTwins] at ht
  exact ⟨ht.2.1.1,ht.2.1.2,ht.2.2.2⟩

structure Match (g : TopBatch.Next.Layout) (T : Tree) (f : Tree.Prepare) (z : G)
    (j m n : Nat) (l r : Shape) : Prop where
  node : Node T f z j (.join m n g.cap l r)
  rows : g.m = ((scan T f).run z (2*j) l).batch.length
  cols : g.n = ((scan T f).run z (2*j+1) r).batch.length
  prior : g.r = ((scan T f).run z j (.join m n g.cap l r)).first.length

theorem batch_eq (h : Match g T f z j m n l r) (u v : Nat) :
    goal (values (h.node.left.output u)) (values (h.node.right.output v))
      (agree m) pack g.cap = ((scan T f).run z j (.join m n g.cap l r)).batch := by
  rw [Rules.run]
  rfl

def Match.model (h : Match g T f z j m n l r) (u v : Nat) : Model g where
  left := h.node.left.output u
  right := h.node.right.output v
  mod := m
  prior := ((scan T f).run z j (.join m n g.cap l r)).first
  value := (scan T f).read z j
  align := by
    refine ⟨?_,?_,h.prior,?_⟩
    · rw [values,List.length_map]
      exact h.rows
    · rw [values,List.length_map]
      exact h.cols
    · rw [batch_eq h u v]
      exact of_scan h.node.clear h.node.unique

theorem result (h : Match g T f z j m n l r) (u v : Nat) : (h.model u v).batch =
    ((scan T f).run z j (.join m n g.cap l r)).batch := batch_eq h u v

#print axioms result
end
end Alias29.U2752.JoinNode

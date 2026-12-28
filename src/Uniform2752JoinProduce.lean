import Uniform2752JoinNode
import Uniform2752JoinHandover

/-! Both kinds of child supply an ordered pointer array and full values
at the allocated slots. The matcher reads the actual layout of each. -/

namespace Alias29.U2752.JoinNode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinReplay Uniform2752.JoinClean
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinStore Uniform2752.JoinHeap
open Uniform2752.Trees (Shape)
open JoinRecover (Child)
open JoinAction (Model values slots ChildOutput Inputs Old Located Later)
open TopBatch.Next (Layout)
open TopBatch (w read)
open JoinBand (Stored Data)
open OwnerMatched (Site)
open TopSeek (loc)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

local instance passEq : DecidableEq Body := Classical.typeDecidableEq _

structure Produced (s : MachineState) (d m : Nat) (c : Child) : Prop where
  output : ChildOutput s d c m
  stored : Stored s c.start m c.value (slots c)

variable {g : TopBatch.Next.Layout} {s t : MachineState} {d m : Nat} {c : Child}

theorem Produced.move (ok : Produced s d m c) (f : Later g s t) (loc : Located g c)
    (al : c.start%8 = 0)
    (bounds : d%4 = 0 ∧ g.d+4*g.cap ≤ d ∧ d+4*(values c).length ≤ 2^24) :
    Produced t d m c := by
  have band : JoinBand.Band s t c.start (c.start+32*(slots c).length) :=
    fun z lo _ v => f z (loc.2.1.trans lo) v
  exact ⟨ok.output.move f loc bounds,band.stored loc.2.2 al le_rfl ok.stored⟩

theorem Produced.data (ok : Produced s d m c) : Data s c.start c.value (slots c) :=
  ok.stored.data

theorem Produced.first (ok : Produced s d m c) :
    Stored s c.start m c.value c.first := by
  intro i hi
  have lt : i < (slots c).length := by
    rw [slots,cells,List.length_append]
    omega
  have recd := ok.stored i lt
  have eq : (slots c)[i] = c.first[i] := by
    unfold slots cells at lt ⊢
    exact List.getElem_append_left hi
  rw [eq] at recd
  exact recd

variable {T : Tree} {f : Tree.Prepare} {z : G} {j n : Nat} {l r : Shape} {q : Hash}
  {u v p k i : Nat} {b : Word}

theorem child_eq (h : Match g T f z j m n l r) (u v : Nat) :
    JoinLive.child (h.model u v) = h.node.output g.a := by
  have eq := result h u v
  unfold JoinLive.child
  simp only [eq]
  rfl

theorem Match.execute (h : Match g T f (JoinWrite.table q) j m n l r)
    (shape : fits T.layer j (.join m n g.cap l r) = true)
    (site : Site b i) (pc : s.pc = loc b (i+60)) (start : HT3.Loop.Input g p k s)
    (left : Produced s g.l m (h.node.left.output u))
    (right : Produced s g.q m (h.node.right.output v))
    (lo : Located g (h.node.left.output u)) (hi : Located g (h.node.right.output v))
    (al : u%8 = 0) (ar : v%8 = 0)
    (old : Old g s (h.node.left.output u) (h.node.right.output v) (h.node.output g.a).first)
    (prior : Stored s g.a k (h.node.output g.a).value (h.node.output g.a).first)
    (head : s.getMem (w (g.f+32)) =
      w (Uniform2752.JoinPackets.header (T.producer j) (pack 0 0)))
    (tree : s.getMem 0x2008 = (T.producer j).tree) :
    ∃ t ys blocks cycles, OwnerLoop.Run q s t blocks cycles ∧
      OwnerLoop.Batch q b i g p k s t ys blocks cycles ∧
      g.r+blocks = (slots (h.node.output g.a)).length ∧
      read t (g.f+52) = g.d+4*(h.node.output g.a).batch.length ∧
      JoinPick.Links t g.a (h.node.left.output u) (h.node.right.output v)
        (slots (h.node.output g.a)) ∧
      Produced t g.d k (h.node.output g.a) := by
  rw [fits,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at shape
  let cfg : JoinLive.Config (h.model u v) q :=
    ⟨T,f,j,shape.1.1.1,rfl,lo,hi,al,ar⟩
  have wire : JoinLive.Wire cfg s := ⟨head,tree,left.data,right.data⟩
  have inputs : Inputs (h.model u v) s := ⟨left.output,right.output,old⟩
  obtain ⟨t,ys,blocks,cycles,path,done,count,out,used,vals⟩ :=
    JoinLive.handoff cfg site pc start inputs wire prior
  rw [child_eq h u v] at count out vals
  rw [result h u v] at used
  exact ⟨t,ys,blocks,cycles,path,done,count,used,vals.links,out,vals.stored⟩

#print axioms Match.execute
end
end Alias29.U2752.JoinNode

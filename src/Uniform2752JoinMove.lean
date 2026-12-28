import Uniform2752JoinReplayLinks
import HT3LoopInput2752

/-! The physical inputs of an internal node remain available across
all branches. At initialization, COMPLETE is also writable. -/

namespace Alias29.U2752.JoinLive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinStore
open JoinAction (Model Located Later slots)
open JoinRecover (Child PairAt)
open JoinBand (Data Band Stored)
open TopBatch (w small Items read completed read_congr)
open TopBatch.Next (Layout Frame)
open HT3.Loop (Bounds Live)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000

local instance stateEq : DecidableEq Body := Classical.typeDecidableEq _

variable {g : TopBatch.Next.Layout} {s t : MachineState} {a : Model g} {q : Hash}
  {cfg : Config a q} {p m n : Nat} {U : List Body}

theorem child_move {c : Child} (loc : Located g c) (al : c.start%8 = 0) (f : Later g s t)
    (h : Data s c.start c.value (slots c)) : Data t c.start c.value (slots c) := by
  have band : Band s t c.start (c.start+32*(slots c).length) :=
    fun z lo _ v => f z (loc.2.1.trans lo) v
  exact band.data loc.2.2 al le_rfl h

theorem Wire.move (h : Wire cfg s) (b : Bounds g p m) (after : Later g s t)
    (tree : t.getMem 0x2008 = s.getMem 0x2008) (head : Band s t (g.f+32) (g.f+40)) :
    Wire cfg t := by
  have := b.aligned.1
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  have := g.array.2
  have eq : (w (g.f+32)).toNat = g.f+32 := small (by omega)
  exact ⟨(head.word (by omega) (w (g.f+32)) (by omega) (by omega) (by omega)).trans h.head,
    tree.trans h.tree,child_move cfg.left cfg.alignL after h.left,
    child_move cfg.right cfg.alignR after h.right⟩

theorem Wire.kept (h : Wire cfg s) (b : Bounds g p m) (f : OwnerLoop.Kept g s t) :
    Wire cfg t := by
  refine h.move b (JoinAction.later_of_keep b f.frame) f.tree ?_
  intro z lo hi v
  have := b.parent.1
  have := b.parent.2.2
  have := g.frame.2.2
  have := g.children.2
  exact f.frame z v (.inr (by omega)) (by omega) (by omega) (.inl (by omega))

structure State (cfg : Config a q) (m : Nat) (s : MachineState) (U : List Body) : Prop where
  wire : Wire cfg s
  stored : JoinPick.Linked s g.a m a.left a.right a.value (cells a.prior U)

theorem size (b : Bounds g p m) (n : Nat) (lim : n ≤ g.r+g.cap) :
    g.a+32*n ≤ g.d := by have := b.space;omega

theorem State.turn (h : State cfg m s U) (b : Bounds g p m)
    (lim : (cells a.prior U).length ≤ g.r+g.cap) (f : Frame g s t) :
    State cfg m t U := by
  have := g.frame.2.2
  have := g.children.2
  have := g.array.2
  have band : Band s t g.a g.d := fun z lo hi v => f z v (by omega) (.inl (by omega))
  exact ⟨h.wire.kept b (OwnerLoop.keep b f),
    h.stored.band band (by omega) b.aligned.2 (size b _ lim)⟩

theorem State.setup (h : Wire cfg s) (b : Bounds g p m)
    (stored : Stored s g.a m a.value a.prior) (old : JoinAction.Old g s a.left a.right a.prior) (mem : t.mem = (completed s g.f).mem) :
    State cfg m t [] := by
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  have := g.array.2
  have := b.parent.1
  have := b.parent.2.2
  have keep (z : Nat) (valid : TopBatch.Valid z) (away : z ≠ g.f+44) :
      read t z = read s z := (read_congr mem z).trans (HT3.Loop.complete g s z valid away)
  have band : Band s t g.a g.d := fun z lo _ v => keep z v (by omega)
  refine ⟨h.move b (fun z lo v => keep z v (by omega))
    (OwnerLoop.tree (keep _ ⟨by decide,by decide⟩ (by omega))
      (keep _ ⟨by decide,by decide⟩ (by omega)))
    (fun z _ hi v => keep z v (by omega)),?_⟩
  have prior : cells a.prior [] = a.prior := by simp [cells]
  rw [prior]
  have room : g.a+32*a.prior.length ≤ g.d := by rw [← a.align.prior];exact g.slots.2
  have linked : JoinPick.Linked s g.a m a.left a.right a.value a.prior :=
    ⟨stored,JoinPick.of_old old b.aligned.2 (by omega)⟩
  exact linked.band band (by omega) b.aligned.2 room

theorem State.insert {b : Word} {r i j : Nat} {x : Body} {xs : Items} {u : MachineState}
    (h : State cfg m s U) (bounds : Bounds g p m)
    (live : Live g p m (cells a.prior U).length s xs i j)
    (pair : PairAt a.left a.right x (s.getReg .x17) (s.getReg .x18))
    (ready : TopHash.PairReady s)
    (allocate : cells a.prior (U ++ [x]) = cells a.prior U ++ [x])
    (distinct : ((cells a.prior U ++ [x]).map a.value).Nodup)
    (kept : OwnerLoop.Kept g s t)
    (ins : OwnerMatched.Inserted b r s u (q (OwnerMatched.request s)) (cells a.prior U).length m)
    (saved : TopCombine.Saved u t (TopHash.slot s))
    (keep : (∀ z < (cells a.prior U).length, ¬ HT3.Matched.equal s (q (OwnerMatched.request s)) z) →
      JoinExtend.Kept s u) : State cfg m t (U ++ [x]) := by
  refine ⟨h.wire.kept bounds kept,?_⟩
  rw [allocate]
  refine h.stored.use bounds live cfg.inner (h.wire.answer live.cur.ready.ctl.frame pair)
    distinct ins saved keep pair ?_
  obtain ⟨x,hx,y,hy,eq,left,right⟩ := pair
  exact ⟨ready.left,ready.right,_,_,eq,pointed h.wire.left hx left,pointed h.wire.right hy right⟩

#print axioms State.insert
#print axioms State.turn
#print axioms State.setup
end
end Alias29.U2752.JoinLive

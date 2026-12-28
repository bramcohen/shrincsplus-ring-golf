import Uniform2752JoinFixedControl
import Uniform2752JoinCanLeaf

/-! A tip input at a saved triple address below the producer frames. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap Uniform2752.JoinReplay
open Uniform2752.JoinPackets (Body Producer)
open TopHash (triple Span)
open LowerFrames (base count_le)
open JoinSweep (Cursor)
open Uniform2752.JoinStore
open JoinNode (Node)
open JoinSweep (Saved Move buffer)
open LowerFrames (capacity)
open LowerFrames (seekPC)
open TopBatch (w read small)
open TopHash (start)
open RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

structure TripleAt (s : MachineState) (x : Word) (b : Body) : Prop where
  span : Span x 72
  x0 : (s.getMem (x+16)).toNat ≤ 1
  x1 : (s.getMem (x+40)).toNat ≤ 1
  mask : (s.getMem (x+16)).toNat + 2*(s.getMem (x+40)).toNat +
    4*(s.getMem (x+64)).toNat = b.2.1.val
  a0 : s.getMem x = b.2.2 0
  a1 : s.getMem (x+8) = b.2.2 1
  b0 : s.getMem (x+24) = b.2.2 2
  b1 : s.getMem (x+32) = b.2.2 3
  c0 : s.getMem (x+48) = b.2.2 4
  c1 : s.getMem (x+56) = b.2.2 5

variable {s t : MachineState} {x : Word} {b : Body} {p : Producer} {l : Layer} {j : Nat}

theorem TripleAt.band {v u : Nat} (h : TripleAt s x b)
    (same : JoinBand.Band s t v u) (lim : u ≤ 2^24)
    (lo : v ≤ x.toNat) (before : x.toNat+72 ≤ u) : TripleAt t x b := by
  have al := h.span.align
  have mem (off : Word) (aligned : off.toNat%8 = 0) (le : off.toNat ≤ 64) :
      t.getMem (x+off) = s.getMem (x+off) := by
    have bound : x.toNat+off.toNat < 2^64 := by omega
    have eq := BitVec.toNat_add_of_lt bound
    exact same.word lim _ (by omega) (by omega) (by omega)
  have zero := mem 0#64 (by decide) (by decide)
  rw [BitVec.add_zero] at zero
  refine ⟨h.span,?_,?_,?_,zero.trans h.a0,?_,?_,?_,?_,?_⟩
  all_goals simp only [mem 8 (by decide) (by decide),mem 16 (by decide) (by decide),
    mem 24 (by decide) (by decide),mem 32 (by decide) (by decide),mem 40 (by decide) (by decide),
    mem 48 (by decide) (by decide),mem 56 (by decide) (by decide),mem 64 (by decide) (by decide)]
  all_goals first | exact h.x0 | exact h.x1 | exact h.mask | exact h.a1 | exact h.b0 | exact h.b1 | exact h.c0 | exact h.c1

theorem TripleAt.move (h : TripleAt s x b) (cur : Cursor l s j t)
    (hi : j < LowerFrames.count l) (before : x.toNat+72 ≤ base j) : TripleAt t x b := by
  have := count_le l
  have lim : base (j+1) ≤ 2^24 := by unfold base;omega
  exact h.band cur.frames lim h.span.lo (by unfold base at before ⊢;omega)

theorem TripleAt.input (h : TripleAt s (triple s) b)
    (head : (TopHash.header s).toNat = Uniform2752.JoinHeader.base p)
    (tree : s.getMem 0x2008 = p.tree) : Input s p b :=
  ⟨head,tree,h.x0,h.x1,h.mask,h.a0,h.a1,h.b0,h.b1,h.c0,h.c1⟩

#print axioms TripleAt.band
#print axioms TripleAt.move
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip

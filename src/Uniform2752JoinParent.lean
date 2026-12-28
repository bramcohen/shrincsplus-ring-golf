import Uniform2752JoinReturned

/-! The parent fields that do not come from its children. -/

namespace Alias29.U2752.JoinNode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (read w small)
open TopBatch.Next (Layout)
open JoinAction (slots Located)
open JoinPick (Resident)
open JoinRecover (Child)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (read_word)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

structure Parent (g : TopBatch.Next.Layout) (p k : Nat) (s : MachineState) : Prop extends HT3.Loop.Bounds g p k where
  frame : s.getReg .x4 = w g.f
  capacity : 0 < g.cap
  kids : read s (g.f+16) = g.kids
  parentEq : read s (g.f+20) = p
  modulus : read s (p+12) = k
  out : read s (g.f+48) = g.d
  empty : read s (g.f+52) = g.d
  stop : read s (g.f+56) = g.d+4*g.cap
  kidsAligned : g.kids%8 = 0

variable {s : MachineState} {m p k : Nat} {g : TopBatch.Next.Layout} {l r : Child}

theorem Parent.receive (h : Parent g p k s)
    (left : Returned s g.kids g.l m l) (right : Returned s (g.kids+64) g.q m r)
    (lo : g.d+4*g.cap ≤ l.start) (hi : g.d+4*g.cap ≤ r.start)
    (rows : g.m = l.batch.length) (cols : g.n = r.batch.length) :
    Pre g p k s ∧ Located g l ∧ Located g r ∧
      Resident s g.a g.cap m (TopSeek.field s 16) l ∧
      Resident s g.a g.cap m (TopSeek.field s 16+64) r := by
  have pre : Pre g p k s := by
    refine ⟨h.toBounds,h.frame,h.capacity,h.kids,h.parentEq,h.modulus,h.out,h.empty,h.stop,
      left.out,?_,right.out,?_⟩
    · rw [rows];exact left.used
    · rw [cols];exact right.used
  have := g.frame.2.2
  have := g.children.2
  have := h.kidsAligned
  have lb : g.l ≤ 2^24 := by have := g.left.2.2;omega
  have rb : g.q ≤ 2^24 := by have := g.right.2.2;omega
  rw [pre.childAddr,show w g.kids+64 = w (g.kids+64) from bv_ofNat_add _ _]
  exact ⟨pre,left.located lo lb,right.located hi rb,
    left.resident pre h.kidsAligned g.frame.2.2 (by omega) lo lb,
    right.resident pre (by omega) (by omega) (by omega) hi rb⟩

#print axioms Parent.receive
end
end Alias29.U2752.JoinNode

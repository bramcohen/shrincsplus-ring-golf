import Uniform2752JoinInnerUpdate

/-! STEP counts completed draws. A nonzero cursor means that the
current draw has also returned, even if its partner list is exhausted.
The children may already have delivered more during a nested call. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinClean (scan pack)
open Uniform2752.JoinReuse (Pair)
open Uniform2752.JoinPackets (header)
open Uniform2752.Trees (Shape)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall
open JoinNode (Node Match)
open JoinAction (slots)
open TopBatch.Next (Layout)
open TopBatch (w read)
open LowerFrames (count_le count base capacity modulus)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

def stepAt (s : MachineState) (j : Nat) := read s (base j+24)
def cursorAt (s : MachineState) (j : Nat) := read s (base j+28)
def drawsAt (s : MachineState) (j : Nat) :=
  stepAt s j + if cursorAt s j = 0 then 0 else 1

def Seen (s : MachineState) (a : Layer) (j n : Nat) :=
  (n+1)/2 ≤ delivered s a (2*j) ∧ n/2 ≤ delivered s a (2*j+1)

def Covered (s : MachineState) (a : Layer) :=
  ∀ j, 1 ≤ j → 2*j+1 < count a → Seen s a j (drawsAt s j)

variable {plan : Plan} {a : Layer} {q : Hash} {s t : MachineState}
  {T : Tree} {f : Tree.Prepare} {i j n blocks added : Nat}

theorem Changed.monotone (h : Changed plan a q s t T f i blocks added)
    (lo : 2 ≤ j) (hi : j < count a) : delivered s a j ≤ delivered t a j := by
  by_cases e : i = j
  · subst j;rw [h.length];omega
  · exact (h.others j lo hi e).symm.le

theorem Patch.draws (p : Patch a i s t) (hi : i < count a) (hj : j < count a)
    (ne : i ≠ j) : drawsAt t j = drawsAt s j := by
  have := count_le a
  have frm := p.frames hi hj ne
  rw [drawsAt,drawsAt,stepAt,stepAt,cursorAt,cursorAt,
    frm (base j+24) (by omega) (by omega) ⟨by unfold base;omega,by unfold base;omega⟩,
    frm (base j+28) (by omega) (by omega) ⟨by unfold base;omega,by unfold base;omega⟩]

theorem Covered.update (h : Covered s a) (hi : i < count a)
    (u : Changed plan a q s t T f i blocks added)
    (active : 2*i+1 < count a → Seen s a i (drawsAt t i)) : Covered t a := by
  intro j lo hj
  have seen : Seen s a j (drawsAt t j) := by
    by_cases e : i = j
    · subst j;exact active hj
    · rw [u.patch.draws hi (by omega) e];exact h j lo hj
  exact ⟨seen.1.trans (u.monotone (by omega) (by omega)),
    seen.2.trans (u.monotone (by omega) hj)⟩

theorem Seen.returned (h : Seen s a j n)
    (fresh : delivered t a (requestIndex j n) = delivered s a (requestIndex j n)+1)
    (left : delivered s a (2*j) ≤ delivered t a (2*j))
    (right : delivered s a (2*j+1) ≤ delivered t a (2*j+1)) :
    Seen t a j (n+1) := by
  unfold Seen at *
  unfold requestIndex at fresh
  by_cases even : n%2 = 0
  · rw [even,Nat.add_zero] at fresh;omega
  · rw [show n%2 = 1 by omega] at fresh;omega

#print axioms Covered.update
#print axioms Seen.returned
end
end Alias29.U2752.JoinSweep

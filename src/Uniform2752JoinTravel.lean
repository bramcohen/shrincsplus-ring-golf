import Uniform2752JoinCovered

/-! A section of the lower lazy execution. The index bounds the
lowest frame it may touch, so a nested call preserves its caller's
pending step and the number of outputs already issued by the caller. -/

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
open JoinBand (Band)
open Signer.Scan.RingRows (Run)
open LowerFrames (count_le count base capacity modulus list_span)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

structure Travel (a : Layer) (q : Hash) (T : Tree) (f : Tree.Prepare) (i : Nat)
    (p r : Plan) (s t : MachineState) (blocks : Nat) : Prop where
  run : Run q s t blocks
  regs : RegsPreserved JoinPick.changes s t
  memory : Retained s t
  earlier : Band s t 0x2060 (base i)
  tree : t.getMem 0x2008 = s.getMem 0x2008
  saved : AllSaved r a q t T f
  covered : Covered t a
  child : r.child = p.child
  label : r.label = p.label
  price : blocks + cost r.charge (count a-2) = cost p.charge (count a-2)
  grows : ∀ j, 2 ≤ j → j < count a → delivered s a j ≤ delivered t a j

variable {a : Layer} {q : Hash} {T : Tree} {f : Tree.Prepare} {p r v : Plan}
  {s t u : MachineState} {i j n m added : Nat}

theorem Travel.trans (h : Travel a q T f i p r s t n) (k : Travel a q T f i r v t u m) :
    Travel a q T f i p v s u (n+m) := by
  refine ⟨h.run.trans k.run,fun x hx => (k.regs x hx).trans (h.regs x hx),
    fun z hz l => (k.memory z hz l).trans (h.memory z hz l),
    fun z l b hz => (k.earlier z l b hz).trans (h.earlier z l b hz),
    k.tree.trans h.tree,k.saved,k.covered,k.child.trans h.child,k.label.trans h.label,
    ?_,fun j l b => (h.grows j l b).trans (k.grows j l b)⟩
  rw [Nat.add_assoc,k.price,h.price]

theorem Travel.lower (h : Travel a q T f i p r s t n) (le : j ≤ i) :
    Travel a q T f j p r s t n :=
  {h with earlier := fun z l b hz => h.earlier z l (by unfold base at b ⊢;omega) hz}

theorem Travel.before (h : Travel a q T f i p r s t n) (hi : i < count a) (lt : j < i) :
    delivered t a j = delivered s a j ∧ stepAt t j = stepAt s j ∧
    cursorAt t j = cursorAt s j := by
  have := count_le a
  have same (x : Nat) (al : x%4 = 0) (bound : x ≤ 60) :
      read t (base j+x) = read s (base j+x) := by
    apply h.earlier
    · unfold base;omega
    · unfold base;omega
    · constructor <;> unfold base <;> omega
  rw [delivered,delivered,stepAt,stepAt,cursorAt,cursorAt,same 4 (by decide) (by decide),
    same 24 (by decide) (by decide),same 28 (by decide) (by decide)]
  exact ⟨rfl,rfl,rfl⟩

theorem Travel.write (hi : i < count a) (path : Run q s t n)
    (st : JoinPick.Stable s t (start a i) (capacity a i))
    (up : Changed p a q s t T f i n added) (cov : Covered s a)
    (active : 2*i+1 < count a → Seen s a i (drawsAt t i)) :
    Travel a q T f i p (p.debit i n) s t n := by
  have := count_le a
  have lo : 0xc0000 ≤ start a i := (list_span hi.le).1
  have endPos := end_eq hi
  have bound := (list_span (j := i+1) hi).2.1
  change start a (i+1) ≤ 0xfcf000 at bound
  unfold buffer at endPos
  refine ⟨path,st.regs,?_,?_,st.tree,up.saved,cov.update hi up active,rfl,rfl,up.costEq,
    fun _ l b => up.monotone l b⟩
  · intro z v ok
    apply up.patch.keep z v
    all_goals unfold base at *;omega
  · intro z l b v
    exact up.patch.keep z v (.inr l) (.inl b) (.inl (by unfold base at b;omega))

#print axioms Travel.trans
#print axioms Travel.write
end
end Alias29.U2752.JoinSweep

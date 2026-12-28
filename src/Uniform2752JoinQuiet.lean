import Uniform2752JoinTravel

/-! Ordinary dispatch and return steps change no memory. They preserve
both the saved producer states and their outstanding costs. -/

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
open LowerFrames (count_le count base capacity modulus)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

structure ModeZero (a : Layer) (s : MachineState) : Prop where
  mode : s.getReg .x7 = 0
  clean : s.getReg .x26 = 0
  root : s.getReg .x6 = 0x92040
  last : s.getReg .x28 = w (base (count a-1))
  ports : TopHash.Ports s

variable {a : Layer} {q : Hash} {T : Tree} {f : Tree.Prepare} {p r v : Plan}
  {s t u : MachineState} {i j n m added : Nat}

theorem ModeZero.later (h : ModeZero a s) (same : RegsPreserved JoinPick.changes s t) :
    ModeZero a t := by
  have b := h.ports
  exact ⟨(same _ (by decide)).trans h.mode,(same _ (by decide)).trans h.clean,
    (same _ (by decide)).trans h.root,(same _ (by decide)).trans h.last,
    ⟨(same _ (by decide)).trans b.mode,(same _ (by decide)).trans b.src,
      (same _ (by decide)).trans b.bytes,(same _ (by decide)).trans b.dst,
      (same _ (by decide)).trans b.radix⟩⟩

theorem Travel.quiet (saved : AllSaved p a q s T f) (cov : Covered s a)
    (path : Steps Signer.image s n m t) (keep : TopSeek.Kept s t) :
    Travel a q T f i p p s t 0 := by
  have mem (z : Nat) : read t z = read s z := TopBatch.read_congr keep.mem z
  have tree : t.getMem 0x2008 = s.getMem 0x2008 := congrFun keep.mem _
  have patch : Patch a 0 s t := ⟨tree,fun z _ _ _ _ => mem z⟩
  refine ⟨.steps path,?_,fun z _ _ => mem z,fun z _ _ _ => mem z,tree,?_,?_,rfl,rfl,
    Nat.zero_add _,?_⟩
  · intro reg out
    exact keep.regs reg (fun bad => out (List.mem_append_left _ bad))
  · intro j lo hi
    exact ((saved j lo hi).preserve patch (by omega) hi (by omega) p.charge rfl).1
  · intro j lo hi
    have e : drawsAt t j = drawsAt s j := by
      rw [drawsAt,drawsAt,stepAt,stepAt,cursorAt,cursorAt,mem,mem]
    have same (k : Nat) : delivered t a k = delivered s a k := by rw [delivered,delivered,mem]
    rw [e,Seen,same,same]
    exact cov j lo hi
  · intro j _ _
    rw [delivered,delivered,mem]

theorem Travel.mode (h : Travel a q T f i p r s t n) (init : ModeZero a s) :
    ModeZero a t := init.later h.regs

#print axioms Travel.quiet
#print axioms Travel.mode
end
end Alias29.U2752.JoinSweep

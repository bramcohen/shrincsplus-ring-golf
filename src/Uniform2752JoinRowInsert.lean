import Uniform2752JoinRowSelected
import Uniform2752JoinRowCursor
import Uniform2752JoinTwinStep
import Uniform2752JoinTwinIssue

/-! The physical write footprint allows the scan to set the twin flag. -/

namespace Alias29.U2752.JoinSweep.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base addr lists count count_le list_span capacity modulus Fields)
open TopBatch (w read small)
open Uniform2752.JoinHeap Uniform2752.JoinProducer
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (layer)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000


variable {l : Layer} {s t : MachineState} {j i n : Nat}

open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Focus AnyAdded)
open JoinPick (changes)

structure Write (s t : MachineState) : Prop where
  frame : t.getReg .x4 = s.getReg .x4
  regs : RegsPreserved (.x26 :: changes) s t
  first : TopHash.start t = TopHash.start s
  last : (TopHash.slot t).toNat = (TopHash.slot s).toNat + 32
  tree : t.getMem 0x2008 = s.getMem 0x2008
  keep : ∀ z : Word, z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat → z ≠ s.getReg .x4 →
    (z.toNat < (TopHash.start s).toNat ∨ (TopHash.slot s).toNat+32 ≤ z.toNat) →
    t.getMem z = s.getMem z

theorem Write.internal {b : Word} {k m : Nat} {ans : BitVec 256}
    (h : OwnerMatched.Inserted b k s t ans n m) (a : JoinPick.AnyInsert s t) :
    Write s t := by
  refine ⟨h.regs _ (by decide),?_,h.startEq,h.endEq,h.receipt.tree,a.keep⟩
  intro r out
  apply h.regs
  intro mem
  apply out
  rcases List.mem_append.mp mem with changed | last
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ changed)
  · exact List.mem_cons.mpr (.inl (List.mem_singleton.mp last))

theorem Write.tip {u : MachineState} (f : TopHash.Frame s u)
    (first : TopHash.start u = TopHash.start s) (pos : TopHash.slot u = TopHash.slot s)
    (a : AnyAdded u t l n) (cur : Focus s j) (hi : j < count l)
    (row : RowFrame l j s) : Write s t := by
  have frame := f.regs .x4 (by decide)
  refine ⟨(a.regs _ (by decide)).trans frame,?_,a.startEq.trans first,
    a.endEq.trans (by rw [pos]),?_,?_⟩
  · intro r out
    have hc : r ∉ TopHash.clobber :=
      fun hr => out (List.mem_cons_of_mem _ (List.mem_append_right _ hr))
    refine (a.regs r ?_).trans (f.regs r hc)
    intro mem
    apply out
    simp only [List.mem_cons,List.not_mem_nil] at mem
    rcases mem with h|h|h|h|h|h
    all_goals first | contradiction | subst r;decide
  · have addr := cur.address hi
    have bound := count_le l
    have p := (row.pointers cur hi).1
    have low : 0xc0000 ≤ start l j := (list_span hi.le).1
    refine (a.keep _ ?_ (.inl ?_)).trans f.tree
    · rw [frame]
      intro e
      rw [← e] at addr
      unfold base at addr
      change 0x2008 = _ at addr
      omega
    · rw [first,p]
      change 0x2008 < _
      omega
  · intro z ok ne far
    exact (a.keep z (by rwa [frame]) (by rwa [first,pos])).trans (f.mem z ok)

#print axioms Write.internal
#print axioms Write.tip
end
end Alias29.U2752.JoinSweep.Physical

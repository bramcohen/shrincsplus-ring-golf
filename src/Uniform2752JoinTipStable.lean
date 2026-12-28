import Uniform2752JoinTipSeek

/-! What survives a successful append besides the values. In particular
the packet's tree word at 0x2008 and the triple below metadata are needed
again on the next iteration. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinPackets (Producer Body)
open TopHash (slot start triple parent modulus)
open HT3.Matched (Table)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {s t : MachineState} {l : Layer} {n cap : Nat} {p : Producer}

structure Layout (s : MachineState) (cap : Nat) : Prop where
  ready : TopHash.TipReady s
  early : (triple s).toNat + 72 ≤ (s.getReg .x4).toNat
  ancestor : (TopHash.parent s).toNat + 64 ≤ (s.getReg .x4).toNat
  extent : (start s).toNat + 32*cap ≤ MEMORY_BYTES
  limit : (TopSeek.field s 8).toNat = (start s).toNat + 32*cap
  nonroot : TopSeek.root s = false
  leaf : TopSeek.tip s = true

theorem Result.before (o : Result l s t n) (h : Table s n 1)
    {a : Word} {size : Nat} (span : TopHash.Span a size)
    (early : a.toNat + size ≤ (s.getReg .x4).toNat)
    (d : Word) (hd : d.toNat < size) : t.getMem (a+d) = s.getMem (a+d) := by
  have bound := h.space.nodeBefore
  have small : MEMORY_BYTES < 2^64 := by decide
  have hi := span.hi
  have lo := span.lo
  have eq : (a+d).toNat = a.toNat + d.toNat := BitVec.toNat_add_of_lt (by omega)
  have lt : (a+d).toNat < (s.getReg .x4).toNat := by omega
  exact o.keep _ (.inr (by omega)) (by intro e;rw [e] at lt;omega) (.inl (by omega))

theorem Result.meta (o : Result l s t n) (h : Table s n 1)
    (d : Word) (lo : 0 < d.toNat) (hi : d.toNat < 64) :
    t.getMem (s.getReg .x4+d) = s.getMem (s.getReg .x4+d) := by
  have base := h.space.nodeFrame.lo
  have bound := h.space.nodeBefore
  have small := (TopHash.slot s).isLt
  have eq : (s.getReg .x4+d).toNat = (s.getReg .x4).toNat + d.toNat :=
    BitVec.toNat_add_of_lt (by omega)
  exact o.keep _ (.inr (by omega)) (by intro e;rw [e] at eq;omega) (.inl (by omega))

theorem Result.ptr (o : Result l s t n) (h : Table s n 1) :
    triple t = triple s ∧ TopHash.parent t = TopHash.parent s := by
  constructor
  · rw [triple,triple,o.base,o.meta h 40 (by decide) (by decide)]
  · rw [TopHash.parent,TopHash.parent,o.base,o.meta h 16 (by decide) (by decide)]

theorem Result.input (o : Result l s t n) (h : Table s n 1) (r : Layout s cap)
    {b : Body} (input : Input s p b) : Input t p b := by
  have head : TopHash.header t = TopHash.header s := by
    rw [TopHash.header,TopHash.header,o.base,o.meta h 32 (by decide) (by decide)]
  have keep (d : Word) (hd : d.toNat < 72) := o.before h r.ready.nodes r.early d hd
  have zero := keep 0#64 (by decide)
  rw [BitVec.add_zero] at zero
  obtain ⟨a,c,d,e,f,g,i,j,k,m,v⟩ := input
  constructor <;> simp only [head,(o.ptr h).1,o.tree,zero,keep 8 (by decide),keep 16 (by decide),
    keep 24 (by decide),keep 32 (by decide),keep 40 (by decide),keep 48 (by decide),
    keep 56 (by decide),keep 64 (by decide)] <;> assumption

theorem Result.layout (o : Result l s t n) (h : Table s n 1) (r : Layout s cap) :
    Layout t cap := by
  have ptr := o.ptr h
  have ports := r.ready
  have reg := o.regs
  have lim : TopSeek.field t 8 = TopSeek.field s 8 := by
    change (extractWord32 (t.getMem (t.getReg .x4 + 8)) 0).zeroExtend 64 =
      (extractWord32 (s.getMem (s.getReg .x4 + 8)) 0).zeroExtend 64
    rw [o.base,o.meta h 8 (by decide) (by decide)]
  have left : TopSeek.field t 16 = TopSeek.field s 16 := by
    change (extractWord32 (t.getMem (t.getReg .x4 + 16)) 0).zeroExtend 64 =
      (extractWord32 (s.getMem (s.getReg .x4 + 16)) 0).zeroExtend 64
    rw [o.base,o.meta h 16 (by decide) (by decide)]
  refine ⟨⟨⟨(reg _ (by decide)).trans ports.mode,(reg _ (by decide)).trans ports.src,
    (reg _ (by decide)).trans ports.bytes,(reg _ (by decide)).trans ports.dst,
    (reg _ (by decide)).trans ports.radix⟩,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · rw [o.base]; exact ports.nodeFrame
  · rw [ptr.1]; exact ports.nodes
  · rw [ptr.1,o.base]; exact r.early
  · rw [ptr.2,o.base]; exact r.ancestor
  · rw [o.startEq]; exact r.extent
  · rw [lim,o.startEq]; exact r.limit
  · rw [TopSeek.root,o.base,reg .x6 (by decide)]; exact r.nonroot
  · rw [TopSeek.tip,left]; exact r.leaf

theorem Result.space (o : Result l s t n) (h : Table s n 1) (r : Layout s cap)
    (room : n+1 < cap) : Table t (n+1) 1 := by
  have prev := (o.ptr h).2
  have upper := r.extent
  have base := h.before
  have low := h.space.nodeFrame.lo
  have align := h.aligned
  have count := h.count
  have addr := o.endEq
  have parentBound := r.ancestor
  refine ⟨⟨?_,?_,⟨by omega,by omega,by omega⟩,?_,?_⟩,?_,?_,o.count,h.fit,?_⟩
  · rw [o.base]; exact h.space.nodeFrame
  · rw [prev]; exact h.space.parentFrame
  · rw [o.base]; omega
  · rw [prev]; omega
  · rw [o.base,o.startEq]; exact h.before
  · rw [o.startEq]; exact h.aligned
  · rw [modulus,prev,o.before h h.space.parentFrame r.ancestor 8 (by decide)]
    exact h.modEq

#print axioms Result.input
#print axioms Result.space
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip

import Alias29RingBatch
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200
open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

namespace Batch

structure Span (p : Batch) (i j : Nat) (s t : MachineState) (x y : Option Node) : Prop where
  regs : RegsPreserved modified s t
  changed : MemEqOutside ((p.out i,p.out j)::slots p.slot) s t
  left : SavedAt s t p.slot x
  right : SavedAt s t 8192 y

variable {p : Batch} {i j k : Nat} {s t u : MachineState} {x y z w : Option Node}
theorem Span.same (p : Batch) (i : Nat) (s : MachineState) : Span p i i s s none none :=
  ⟨fun _ _ => rfl,fun _ _ => rfl, SavedAt.same _ _,SavedAt.same _ _⟩
theorem Span.comp (f : Span p i j s t x y) (g : Span p j k t u z w) (h : i ≤ j) (h' : j ≤ k) :
    Span p i k s u (z.or x) (w.or y) := by
  refine ⟨fun r hr => (g.regs _ hr).trans (f.regs _ hr),?_,
    SavedAt.comp p.good.low f.left g.left,SavedAt.comp (by decide) f.right g.right⟩
  intro a ha
  simp only [List.forall_mem_cons,out] at ha
  exact (g.changed a (by simp only [List.forall_mem_cons,out];exact ⟨by omega,ha.2⟩)).trans
    (f.changed a (by simp only [List.forall_mem_cons,out];exact ⟨by omega,ha.2⟩))

theorem Span.single {a : ResultNode} {m n : Nat}
    (h : SiteEnd (p.spec i) s (p.out i) i p.width (p.input i) t a m n) :
    Span p i (i+1) s t a.sibling a.guard ∧ AtNode t (p.out i) a.final := by
  obtain ⟨u,g,_,d⟩ := h.updates
  have l := p.lo
  have r := p.good.2.1
  have un (v : Nat) (hv : v ≤ 9664) : SavedAt u t v none := by
    intro z lz hz
    apply d.2
    unfold out
    exact fun _ => .inl (by omega)
  refine ⟨⟨h.regs,?_,SavedAt.comp p.good.low g.xok (un p.slot r),
      SavedAt.comp (by decide) g.yok (un 8192 (by decide))⟩,d.1 trivial⟩
  intro z hz
  simp only [List.forall_mem_cons] at hz
  apply Eq.trans _ (g.m z hz.2)
  apply d.2
  intro _
  have hh := hz.1
  unfold out at hh ⊢
  omega

theorem Span.remote (f : Span p i j s t x y) (l : j ≤ p.width) (z : Word)
    (a : 65536 ≤ z.toNat) (b : z.toNat < p.out i ∨ p.out j ≤ z.toNat) :
    t.getMem z = s.getMem z := by
  apply f.changed
  have := p.good.2.1
  simp only [List.forall_mem_cons,slots,List.not_mem_nil,false_implies,implies_true,and_true]
  omega

theorem Span.node (f : Span p i j s t x y) (l : j ≤ p.width) {a : Nat} {v : Node} (ok : Valid a)
    (lo : 65536 ≤ a) (b : a+24 ≤ p.out i ∨ p.out j ≤ a)
    (e : AtNode s a v) : AtNode t a v := by
  have := ok.2
  refine SavedAt.keep (by omega) ?_ e
  intro z lz hz
  exact f.remote l z (by omega) (by omega)

theorem Span.seed (f : Span p i j s t x y) {a : BitVec 128} (e : SkSeedInMem s a) : SkSeedInMem t a := by
  have keep (z : Word) (hz : z.toNat < 4096) : t.getMem z = s.getMem z := by
    apply f.changed
    have := p.good.1
    have := p.lo
    simp only [List.forall_mem_cons,slots,out,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  exact ⟨(keep _ (by decide)).trans e.1,(keep _ (by decide)).trans e.2⟩
#print axioms Span.single
end Batch
end Alias29.Images.Ring

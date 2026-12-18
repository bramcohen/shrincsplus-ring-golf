import Alias29RingSpan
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

open FieldTree.Sr (Amt)
namespace Batch
variable {p : Batch} {i : Nat} {s t : MachineState}

theorem move {a : ResultNode} {m n : Nat} (r : LoopAt p i s) (l : i < p.width)
    (h : SiteEnd (p.spec i) s (p.out i) i p.width (p.input i) t a m n) : LoopAt p (i+1) t := by
  have f := (Span.single h).1
  obtain ⟨u,g,port,d⟩ := h.updates
  have eq (z : Word) (hz : z.toNat < 65536) : t.getMem z = u.getMem z := by
    have := p.lo
    apply d.2
    unfold out
    exact fun _ => .inl (by omega)
  obtain ⟨op,src,len,dst,_,_⟩ := r.port
  refine ⟨h.pc,
    ⟨(h.regs _ (by decide)).trans op,(h.regs _ (by decide)).trans src,(h.regs _ (by decide)).trans len,
    (h.regs _ (by decide)).trans dst,(eq _ (by decide)).trans port.a,(eq _ (by decide)).trans port.b⟩,
    (h.regs _ (by decide)).trans r.rad,(h.regs _ (by decide)).trans r.want,(h.regs _ (by decide)).trans r.slot,
    (h.regs _ (by decide)).trans r.guard,h.idx,(h.regs _ (by decide)).trans r.lim,
    (h.regs _ (by decide)).trans r.base,(h.regs _ (by decide)).trans r.width,?_,(h.regs _ (by decide)).trans r.src,
    fun z => (h.regs _ (by decide)).trans (r.cap z),⟨fun z => f.seed (r.read.seed z),?_⟩⟩
  · rw [h.dst,show p.out i + 32 = p.out (i+1) by unfold out;omega]
  · intro z j hj k hk
    obtain ⟨rr,v,w⟩ := r.read.pairs z j hj k hk
    refine ⟨rr,v,f.node l v rr.1 ?_ w⟩
    unfold remote out at rr
    unfold out
    omega

structure Values where
  data : Nat → Node
  sibling : Option Node
  guard : Option Node
def extend (i : Nat) (x : ResultNode) (v : Values) : Values :=
  ⟨fun j => if j = i then x.final else v.data j,v.sibling.or x.sibling,v.guard.or x.guard⟩
def sweep (p : Batch) : Nat → Nat → OracleComp HashSpec Values
  | 0,_ => pure ⟨fun _ => 0,none,none⟩
  | n+1,i => Body (p.spec i) (p.input i) >>= fun x => extend i x <$> sweep p n (i+1)
structure Ready (p : Batch) (s : MachineState) (i : Nat) (t : MachineState) (v : Values) (k n : Nat) : Prop where
  loop : LoopAt p p.width t
  span : Span p i p.width s t v.sibling v.guard
  data : ∀ j, i ≤ j → j < p.width → AtNode t (p.out j) (v.data j)
  calls : n = (p.width-i)*(p.cap+1)
def cost (p : Batch) := 37*p.cap+70

theorem sweepRun (n : Nat) (r : LoopAt p i s) (e : i+n = p.width) :
    Amt Sign.image s (sweep p n i) (n*p.cost) (Ready p s i) := by
  induction n generalizing i s with
  | zero =>
    have h : i = p.width := by omega
    subst i
    rw [sweep]
    exact Amt.pure ⟨r,Span.same _ _ _,fun _ l u => False.elim (by omega),by simp⟩
  | succ n ih =>
    have l : i < p.width := by omega
    obtain ⟨h,d,f⟩ := inputs r l
    have b := siteRun h d f
    have hcost : (37*(p.input i).degree+70) = p.cost := by rw [degree,cost]
    rw [hcost] at b
    rw [sweep,Nat.succ_mul]
    refine Amt.bind b (by omega) ?_
    intro t x k m hk g
    obtain ⟨a,y⟩ := Span.single g
    refine mapped (ih (move r l g) (by omega)) _ (by omega) ?_
    intro u z j q v
    refine ⟨v.loop,a.comp v.span (by omega) l,?_,?_⟩
    · intro w h1 h2
      simp only [extend]
      split
      next eq =>
        subst w
        refine v.span.node le_rfl (p.valid l) ?_ ?_ y
        · have := p.lo;unfold out;omega
        · unfold out;omega
      next ne => exact v.data _ (by omega) h2
    · rw [g.calls,degree,v.calls,show p.width-i=(p.width-(i+1))+1 by omega,Nat.succ_mul,Nat.add_comm]
#print axioms sweepRun
end Batch
end Alias29.Images.Ring

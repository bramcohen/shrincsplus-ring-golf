import LowerLeafPrice
import LowerLeafDispatch
namespace Alias29.U2752.LowerLeaf
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 1200000

variable {l : Layer} {h : Hash} {s t : MachineState} {seed : BitVec 128}
  {tree : Word} {g i j : Nat}

def OutsideLeaf (l : Layer) (f : Nat) (flag a : Word) :=
  awayPacket a ∧ awayEnd 0 a ∧ (flag = 0 → a.toNat < buf l ∨ buf l + 24*1134 ≤ a.toNat) ∧
  (a.toNat < 0x80000 + 72*f ∨ 0x80000 + 72*(f+1) ≤ a.toNat)

def modified : List Reg := [.x3,.x4,.x20,.x27] ++ leafRegs ++ loopRegs

def leafSteps (l : Layer) (s : MachineState) (g i : Nat) :=
  5 + loopSteps l (difference l s) (digits l g) + exitCost l g i
def leafCycles (l : Layer) (s : MachineState) (g i : Nat) :=
  5 + loopCycles l (difference l s) (digits l g) + exitCost l g i

structure ResultLeaf (l : Layer) (h : Hash) (s t : MachineState) (seed : BitVec 128)
    (tree : Word) (g i : Nat) : Prop where
  bound : i < size l g
  enter : AtLeaf h l s seed tree g i
  run : Exact h s t (leafSteps l s g i) (leafCycles l s g i) (loopCalls l)
  pc : t.pc = nextPC l g i (s.getReg .x1)
  regs : RegsPreserved modified s t
  frame : ∀ a, OutsideLeaf l (12*g+i) (difference l s) a → t.getMem a = s.getMem a
  traceAt : ∃ u v, Steps Signer.image s 5 5 u ∧ u.mem = s.mem ∧
    u.getReg .x27 = BitVec.ofNat 64 i ∧
    AtChain l u (difference l s) (digits l g) 0 ∧
    Via l h (difference l s) (digits l g) 0 u v ∧ Dispatched l v t g i

theorem ResultLeaf.trace (q : ResultLeaf l h s t seed tree g i) :
    ∃ u v, Steps Signer.image s 5 5 u ∧ u.mem = s.mem ∧
    AtChain l u (difference l s) (digits l g) 0 ∧
    Via l h (difference l s) (digits l g) 0 u v ∧ Dispatched l v t g i := by
  obtain ⟨u,v,p,mem,_,c,path,out⟩ := q.traceAt
  exact ⟨u,v,p,mem,c,path,out⟩

theorem leaf (e : AtLeaf h l s seed tree g i) (hi : i < size l g) (sp : s.getReg .x2 = 0x18d0) :
    ∃ t, ResultLeaf l h s t seed tree g i := by
  obtain ⟨u,p,c,regs,mem⟩ := e.start sp
  obtain ⟨v,r,path,last⟩ := all_chains h c (by unfold digits; omega) (by unfold digits size; omega)
  have kept : RegsPreserved (leafRegs ++ loopRegs) s v :=
    regs.trans path.regs (by decide) (by decide)
  have pc : v.pc = tailPC l := last.pc.trans (if_neg (Nat.lt_irrefl _))
  obtain ⟨t,q,out⟩ := dispatch pc last.ends hi ((kept _ (by decide)).trans e.triples)
    ((kept _ (by decide)).trans e.leaf) ((kept _ (by decide)).trans e.leaves)
    ((kept _ (by decide)).trans e.offset)
  have hp := Exact.trans (Exact.trans (Exact.steps p) r) (Exact.steps q)
  refine ⟨t,hi,e,hp.price_eq rfl rfl (by omega),out.pc.trans (by rw [kept .x1 (by decide)]),
    kept.trans out.regs (by decide) (by decide),?_,u,v,p,mem,
    (regs .x27 (by decide)).trans e.offset,c,path,out⟩
  intro a ha
  have hf : 12*g+i < 992 := by cases l <;> simp only [size,count] at hi <;> omega
  have safe : unaffected l (difference l s) (slot l 0 0) a := by
    refine ⟨ha.1,fun hit => ?_⟩
    have b := ha.2.2.1 hit
    omega
  exact (out.output.outside hf a ha.2.2.2).trans ((path.frame a safe ha.2.1).trans (congrFun mem a))

namespace ResultLeaf

variable (q : ResultLeaf l h s t seed tree g i)

include q

theorem port : LeafMark.Ports t := ⟨(q.regs _ (by decide)).trans q.enter.ports.mode,
  (q.regs _ (by decide)).trans q.enter.ports.input,(q.regs _ (by decide)).trans q.enter.ports.len,
  (q.regs _ (by decide)).trans q.enter.ports.output,(q.regs _ (by decide)).trans q.enter.ports.radix⟩

theorem index : t.getMem 0x2008 = tree := by
  have := buf_range l
  refine (q.frame _ ?_).trans q.enter.index
  unfold OutsideLeaf awayPacket awayEnd
  refine ⟨.inr (.inr rfl),.inl (by decide),fun _ => .inl ?_,.inl ?_⟩ <;>
    change 8200 < _ <;> omega

theorem choice : t.getMem (chosen l) = s.getMem (chosen l) := by
  have lim : (chosen l).toNat < 0x2000 := by cases l <;> decide
  have := buf_range l
  exact q.frame _ (by unfold OutsideLeaf awayPacket awayEnd; omega)

theorem selected (hit : difference l s = 0) : (s.getMem (chosen l)).toNat = 12*g+i := by
  have hi := q.bound
  have hf : 12*g+i < 992 := by cases l <;> simp only [size,count] at hi <;> omega
  have eq := BitVec.sub_eq_iff_eq_add.mp
    (show s.getMem (chosen l) - s.getReg .x4 = 0#64 from hit)
  rw [BitVec.zero_add,q.enter.leaf] at eq
  rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem more (next : i+1 < size l g) : AtLeaf h l t seed tree g (i+1) := by
  obtain ⟨u,v,-,-,-,-,out⟩ := q.trace
  refine ⟨q.pc.trans (if_pos next),q.port,(q.regs _ (by decide)).trans q.enter.top,
    out.dst,out.leaf,(q.regs _ (by decide)).trans q.enter.leaves,out.withinGroup,q.index,?_⟩
  intro j hj
  have hj' : j < 25 := by unfold digits size at hj; omega
  obtain ⟨a,b,c⟩ := LeafPoly.coeff_offsets hj'
  have := buf_range l
  have safe (p : Word) (lo : 0x5000 ≤ p.toNat) (hi : p.toNat < 0x5258) :
      t.getMem p = s.getMem p := q.frame _ (by unfold OutsideLeaf awayPacket awayEnd; omega)
  rw [← q.enter.values j hj,LeafPoly.words,LeafPoly.words,
    safe _ (by omega) (by omega),safe _ (by omega) (by omega),safe _ (by omega) (by omega)]

theorem next (last : i+1 = size l g) (more : g+1 < groups l) : Ready l t (g+1) tree := by
  obtain ⟨u,v,-,-,-,-,out⟩ := q.trace
  have eq : 12*g+i+1 = 12*(g+1) := by have := full more; omega
  have dst := out.dst
  have ix := out.leaf
  rw [eq] at dst ix
  have pc : t.pc = base l + 28 := by rw [q.pc,nextPC,if_neg (by omega),if_pos more]
  exact ⟨pc,dst,ix,q.port.mode,q.port.input,
    q.port.len,q.port.radix,q.index⟩

theorem exit (last : i+1 = size l g) (done : g+1 = groups l) :
    t.pc = s.getReg .x1 &&& ~~~1#64 := by
  rw [q.pc,nextPC,if_neg (by omega),if_neg (by omega)]

end ResultLeaf
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 1300000

variable {l : Layer} {h : Hash} {s t : MachineState} {seed : BitVec 128}
  {tree : Word} {g i : Nat}

def allowance (l : Layer) (g : Nat) := 5 + cyclePrice l 1 (digits l g) + 25
def reserve (l : Layer) (s : MachineState) (g i : Nat) :=
  if 12*g+i ≤ (s.getMem (chosen l)).toNat then surcharge l else 0

theorem ResultLeaf.charged (q : ResultLeaf l h s t seed tree g i) :
    leafCycles l s g i + reserve l t g (i+1) ≤ allowance l g + reserve l s g i := by
  have cap : exitCost l g i ≤ 25 := by unfold exitCost; split_ifs <;> decide
  unfold leafCycles allowance reserve
  rw [q.choice,selected_cost]
  by_cases hit : difference l s = 0
  · have sel := q.selected hit
    rw [if_pos hit,if_neg (by omega),if_pos (by omega)]
    omega
  · rw [if_neg hit]
    split_ifs <;> omega

inductive Batch (l : Layer) (h : Hash) (seed : BitVec 128) (tree : Word) (g : Nat) :
    Nat → MachineState → MachineState → Prop
  | last {i : Nat} {s t : MachineState} (endAt : i+1 = size l g)
      (result : ResultLeaf l h s t seed tree g i) : Batch l h seed tree g i s t
  | next {i : Nat} {s u t : MachineState} (more : i+1 < size l g)
      (result : ResultLeaf l h s u seed tree g i) (rest : Batch l h seed tree g (i+1) u t) :
      Batch l h seed tree g i s t

theorem Batch.regs (q : Batch l h seed tree g i s t) : RegsPreserved modified s t := by
  induction q with
  | last _ r => exact r.regs
  | next _ r _ ih => exact fun x hx => (ih x hx).trans (r.regs x hx)

theorem Batch.next_group (q : Batch l h seed tree g i s t) (more : g+1 < groups l) :
    Ready l t (g+1) tree := by
  induction q with
  | last endAt r => exact r.next endAt more
  | next _ _ _ ih => exact ih

theorem Batch.exit (q : Batch l h seed tree g i s t) (done : g+1 = groups l) :
    t.pc = s.getReg .x1 &&& ~~~1#64 := by
  induction q with
  | last endAt r => exact r.exit endAt done
  | next _ r _ ih => rw [ih,r.regs .x1 (by decide)]

theorem Batch.frame (q : Batch l h seed tree g i s t) (p : Word) (safe : awayPacket p)
    (outside : awayEnd 0 p)
    (triples : p.toNat < 0x80000 + 72*(12*g+i) ∨
      0x80000 + 72*(12*g + size l g) ≤ p.toNat)
    (marks : 12*g+i ≤ (s.getMem (chosen l)).toNat →
      (s.getMem (chosen l)).toNat < 12*g + size l g →
      p.toNat < buf l ∨ buf l + 24*1134 ≤ p.toNat) : t.getMem p = s.getMem p := by
  induction q with
  | last endAt r =>
    refine r.frame _ ⟨safe,outside,fun hit => ?_,by omega⟩
    exact marks (r.selected hit).symm.le (by rw [r.selected hit]; omega)
  | next more r _ ih =>
    have done := ih (by omega) (by rw [r.choice]; intro lo hi; exact marks (by omega) hi)
    refine done.trans (r.frame _ ⟨safe,outside,fun hit => ?_,by omega⟩)
    exact marks (r.selected hit).symm.le (by rw [r.selected hit]; omega)

theorem leaves (e : AtLeaf h l s seed tree g i) (hi : i < size l g)
    (sp : s.getReg .x2 = 0x18d0) (n : Nat) (stop : i+n = size l g) :
    ∃ t k c, Exact h s t k c (loopCalls l*n) ∧ c ≤ allowance l g*n + reserve l s g i ∧
      Batch l h seed tree g i s t := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    obtain ⟨u,r⟩ := leaf e hi sp
    have price := r.charged
    by_cases last : i+1 = size l g
    · have eq : n = 0 := by omega
      subst n
      rw [Nat.mul_one,Nat.mul_one]
      exact ⟨u,_,_,r.run,by omega,.last last r⟩
    · have more : i+1 < size l g := by omega
      obtain ⟨t,k,c,x,b,path⟩ := ih (r.more more) more ((r.regs _ (by decide)).trans sp) (by omega)
      refine ⟨t,_,_,(r.run.trans x).price_eq rfl rfl ?_,?_,.next more r path⟩
      · rw [Nat.mul_succ,Nat.add_comm]
      · rw [Nat.mul_succ]
        omega
end
end Alias29.U2752.LowerLeaf

import LowerLeafRun

/-! A group of twelve or eight leaves. A single reserve pays the
extra three stores and pointer advance for every selected mark.
The reserve is spent at most once because the selected word is
preserved and the machine increments its leaf number. -/

namespace Alias29.U2752.LowerLeaf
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

end Alias29.U2752.LowerLeaf

import VerifierAbsorbRound

/-! Evaluate a complete absorbing digit through the first BEQ and
all BNE tests. A zero-length digit falls through without a query. -/
namespace Alias29.U2752.Verifier.Absorb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open Uniform2753.CountScreen (Row)
open PairWrite (Ends Bank Prefix src dst)
open FoldRound (Node Address)
open PairSelector hiding row
open Pairs (selectorBase Selectors)
set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 950000

private def iterate {α : Type} (f : Nat → Nat → α → α) : Nat → Nat → α → α
  | _, 0, x => x
  | st, n+1, x => iterate f (st+1) n (f st n x)

private theorem succ {α : Type} (f : Nat → Nat → α → α) (st n : Nat) (x : α) :
    iterate f st (n+1) x = iterate f (st+1) n (f st n x) := by rw [iterate]

def ideal (h : Hash) (l : Fin 4) (i : Fin 9) (ys : Ends) (p : Address) :=
  iterate fun st n x => FoldRound.result (h (query l i ys p st n x))

structure Exit (s t : MachineState) (pc : Word) (x : Node) : Prop where
  next : t.pc = pc + 84
  live : FoldRound.live t x
  regs : RegsPreserved loopScratch s t
  mem : Keeps s t

variable {im : Image} {s : MachineState} {pc : Word} {l : Fin 4} {i : Fin 9} {ys : Ends}
  {p : Address} {st n : Nat} {x : Node}

theorem ideal_zero (h : Hash) : ideal h l i ys p st 0 x = x := rfl
theorem ideal_step (h : Hash) : ideal h l i ys p st (n+1) x =
    ideal h l i ys p (st+1) n (FoldRound.result (h (query l i ys p st n x))) :=
  succ (fun j m y => FoldRound.result (h (query l i ys p j m y))) st n x

def Cost (im : Image) (h : Hash) (s t : MachineState) (n : Nat) : Prop :=
  ∀ fuel, evalWithAnswerFn h (Riscv.execute im (fuel+(1+21*n)) s) =
    (evalWithAnswerFn h (Riscv.execute im fuel t)).charge (1+153*n) n

theorem Cost.endStep {t : MachineState} (done : Steps im s 1 1 t) (h : Hash) : Cost im h s t 0 := by
  intro fuel
  simp only [Nat.mul_zero,Nat.add_zero,done.execute,evalWithAnswerFn_map]

theorem Cost.join {u t : MachineState} {h : Hash} (run : Cost im h u t n)
    (go : ∀ fuel, evalWithAnswerFn h (Riscv.execute im (fuel+21) s) =
        (evalWithAnswerFn h (Riscv.execute im fuel u)).charge 153 1) : Cost im h s t (n+1) := by
  unfold Cost at run ⊢
  intro fuel
  rw [show fuel+(1+21*(n+1)) = fuel+(1+21*n)+21 by omega,go,run,charge_charge]
  rw [show 153 + (1+153*n) = 1 + 153*(n+1) by omega, Nat.add_comm 1 n]

attribute [local irreducible] Cost ideal

theorem leave (hc : Half.Layout im pc (FoldRound.body (some 0)))
    (a : Gate s pc l i ys p st 0 x) :
    ∃ t, Steps im s 1 1 t ∧ Exit s t pc x := by
  have cnt : s.getReg .x16 = s.getReg .x8 := by
    rw [a.setup.cursor,a.state.count,FoldRound.counter,Nat.mul_zero,show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    rfl
  exact ⟨_,Half.exit hc a.atGate cnt,⟨rfl,a.state.node,fun _ _ => rfl,fun _ _ => rfl⟩⟩

theorem loop (hc : Half.Layout im pc (FoldRound.body (some 0)))
    (a : Gate s pc l i ys p st n x) (bound : n ≤ (layer l.val).width - 1)
    (small : st+n < 128) (h : Hash) :
    ∃ t, Exit s t pc (ideal h l i ys p st n x) ∧
      Cost im h s t n := by
  induction n generalizing st x s with
  | zero =>
    obtain ⟨t,done,out⟩ := leave hc a
    rw [ideal_zero]
    exact ⟨t,out,Cost.endStep done h⟩
  | succ n ih =>
    obtain ⟨u,b,regs,mem,go⟩ := round hc a (by omega) small h
    obtain ⟨t,out,run⟩ := ih b (by omega) (by omega)
    rw [ideal_step]
    exact ⟨t,⟨out.next,out.live,regs.trans out.regs (fun _ x => x) (fun _ x => x),
      mem.trans out.mem⟩,run.join go⟩

end Alias29.U2752.Verifier.Absorb

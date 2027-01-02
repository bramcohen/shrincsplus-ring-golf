import ReaderPassingUnary2752
import VerifierRingWalkLoop

/-! Exact sibling list through the last direction shuffle, including the empty cut.
See ReaderPassingQueries2752. -/
namespace Alias29.U2752.Verifier.RingSibling
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run slot slot_nat)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1100000
open OracleComp
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open RingWalk (label)
variable {s t u v : MachineState} {h : Hash} {i n : Nat} {w : Word}
private theorem same_query (hd stamp : Word) (x : RingSibling.Label) :
    RingSibling.query hd stamp x = Unary.query hd stamp (label x) := by
  have words : RingSibling.words hd stamp x = Unary.words hd stamp (label x) := by
    funext j
    rcases j with _|_|_|_|_|_|_|_|j <;> rfl
  rw [RingSibling.query,Unary.query,words]

theorem walk_calls (h : Hash) (a : Cursor s i w n) (hi : i < 46) (hn : n < 256) :
    ∃ t, PrefixCalls h image s t (Unary.ordinaryCalls h (s.getMem 4096) (baseTag i w)
      n (label (node s))) ∧ Cursor t i w 0 ∧ Kept s t ∧
      node t = climb h (s.getMem 4096) i w n (node s) := by
  induction n generalizing s with
  | zero => exact ⟨s,steps_calls h (Steps.refl s),a,Kept.refl _,rfl⟩
  | succ n ih =>
    obtain ⟨t,start,r⟩ := prepare a
    obtain ⟨u,finish,b,eq,kept⟩ := r.reply a hi (by omega) (h (hashInput t))
    obtain ⟨v,rest,c,more,res⟩ := ih b (by omega)
    have call := hash_calls h r.op (r.kept.ports a.ports).mode r.valid
    have path := (steps_calls h start).trans (call.trans ((steps_calls h finish).trans rest))
    refine ⟨v,?_,c,kept.trans more,?_⟩
    · rw [eq,kept.mem _ (by decide),r.exact,same_query] at path
      rw [Unary.ordinaryCalls]
      exact path
    · rw [res,eq,r.exact,kept.mem _ (by decide),climb]

theorem row_calls (h : Hash) (hp : s.pc = 7040) (p : Pointers s i)
    (hi : i < 46) (ports : Ports s) :
    let w := s.getMem (slot i)
    ∃ v, Done h s v i ∧ PrefixCalls h image s v
      (Unary.ordinaryCalls h (s.getMem 4096) (baseTag i w) (digit w) (label (mark s i))) := by
  let w := s.getMem (slot i)
  obtain ⟨t,start,load⟩ := setup hp p hi
  have front : Cursor t i w (digit w) :=
    ⟨load.pc,⟨(load.regs _ (by decide)).trans ports.radix,(load.regs _ (by decide)).trans ports.mode,
      (load.regs _ (by decide)).trans ports.source,(load.regs _ (by decide)).trans ports.count,
      (load.regs _ (by decide)).trans ports.dest,(load.mem _).trans ports.pad⟩,load.base,load.serial⟩
  obtain ⟨u,middle,c,kept,final⟩ := walk_calls h front hi (extractByte w 6).isLt
  have ptr : Pointers u i :=
    ⟨(kept.regs _ (by decide)).trans ((load.regs _ (by decide)).trans p.row),
     (kept.regs _ (by decide)).trans ((load.regs _ (by decide)).trans p.index),
     (kept.regs _ (by decide)).trans ((load.regs _ (by decide)).trans p.sibling)⟩
  have row : u.getMem (slot i) = w := by
    exact (kept.mem _ (.inr (.inr (.inr (by rw [slot_nat hi];omega))))).trans (load.mem _)
  have ready := order c.pc ptr hi
  dsimp only at ready
  rw [row] at ready
  obtain ⟨v,last,next,right,left,regs,mem⟩ := ready
  have temp : saved u = node s := by
    rw [← load.original, saved, saved, kept.regs .x20 (by decide), kept.regs .x21 (by decide),
      kept.regs .x22 (by decide)]
  rw [load.mem,load.current] at final middle
  rw [temp,final] at left right
  have tags := (regs .x29 (by decide)).trans c.base
  refine ⟨v,⟨next,?_,left,right,?_,tags,?_,?_,?_⟩,?_⟩
  · rw [← temp,saved,saved,regs .x20 (by decide), regs .x21 (by decide),regs .x22 (by decide)]
  · exact ⟨(regs _ (by decide)).trans c.ports.radix,(regs _ (by decide)).trans c.ports.mode,
      (regs _ (by decide)).trans c.ports.source,(regs _ (by decide)).trans c.ports.count,
      (regs _ (by decide)).trans c.ports.dest,(mem _).trans c.ports.pad⟩
  · rw [regs .x28 (by decide),c.current,tag_zero,tags]
  · intro r hr
    cases r <;> first | exact absurd (by decide) hr |
      exact (regs _ (by decide)).trans ((kept.regs _ (by decide)).trans (load.regs _ (by decide)))
  · exact fun r safe => (mem _).trans ((kept.mem r safe).trans (load.mem _))
  · have run := (steps_calls h start).trans (middle.trans (steps_calls h last))
    simpa only [List.append_nil,List.nil_append] using run

#print axioms walk_calls
#print axioms row_calls
end Alias29.U2752.Verifier.RingSibling

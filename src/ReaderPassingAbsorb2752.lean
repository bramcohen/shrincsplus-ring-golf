import ReaderPassingCalls2752
import VerifierAbsorbTurn

/-! Each selected halfword controls one absorbing call. See ReaderPassingQueries2752. -/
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
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease

def absorbCalls (h : Hash) (l : Fin 4) (i : Fin 9) (ys : Ends) (p : Address) :
    Nat → Nat → Node → List Query
  | _, 0, _ => []
  | st, n+1, x => query l i ys p st n x ::
      absorbCalls h l i ys p (st+1) n (FoldRound.result (h (query l i ys p st n x)))
variable {im : Image} {s : MachineState} {pc : Word} {l : Fin 4} {i : Fin 9} {ys : Ends}
  {p : Address} {st n : Nat} {x : Node}

theorem round_calls (hc : Half.Layout im pc (FoldRound.body (some 0)))
    (a : Gate s pc l i ys p st (n+1) x) (ok : n < (layer l.val).width - 1)
    (small : st + (n+1) < 128) (h : Hash) :
    let y := FoldRound.result (h (query l i ys p st n x))
    ∃ z, Gate z pc l i ys p (st+1) n y ∧ RegsPreserved loopScratch s z ∧ Keeps s z ∧
      PrefixCalls h im s z [query l i ys p st n x] := by
  let j := (layer l.val).schedule i n
  let entry := some (rowPtr l i)
  have cnt : s.getReg .x16 = s.getReg .x8 + BitVec.ofNat 64 (2*(n+1)) := by
    rw [a.setup.cursor]; exact a.state.count
  obtain ⟨u,select,pick,body⟩ := Half.enter hc a.atGate a.setup cnt ok
  have chosen : Keeps s u := fun q _ => pick.mem q
  have bound : j < 10 := (schedule l i n).trans_le (PairWrite.active l i).1
  have args : FoldRound.Args u p st n x j (pair l ys j) entry := by
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,bound,small,template (chosen.prefix a.pairs) n,pick.source⟩
    · unfold FoldRound.live
      rw [pick.regs _ (by decide),pick.regs _ (by decide),pick.regs _ (by decide)]
      exact a.state.node
    all_goals rw [pick.regs _ (by decide)]
    exacts [a.state.mode,a.state.len,a.state.dst,a.state.hdr,a.state.count,a.state.radix,a.state.delta]
  have core : CodeAt im u.pc (FoldRound.body entry) := body
  obtain ⟨pack,op,mode,valid,packet⟩ := FoldRound.prepare core args
  let answer := h (query l i ys p st n x)
  let z := FoldRound.updated u answer entry
  have out := FoldRound.advance args answer
  have tail := FoldRound.after core args.dst answer
  have keep : Keeps u z := by
    intro w hw
    apply out.mem
    obtain ⟨h₁,h₂,h₃⟩ := hw.2 j bound
    rintro (h'|h'|h'|h')
    · exact h₁ h'
    · exact h₂ h'
    · exact h₃ h'
    · have := hw.1; omega
  have mem := chosen.trans keep
  have next : FoldRound.ChainState z p (st+1) n (FoldRound.result answer) entry := by
    refine ⟨out.node,?_,?_,?_,out.hdr,out.count,?_,?_⟩
    all_goals rw [show z = _ from rfl,out.regs _ (by decide)]
    exacts [args.mode,args.len,args.dst,args.radix,args.delta]
  obtain ⟨back,setup⟩ := pick.again a.setup out.pc (out.regs _ (by decide))
    (fun q lo _ _ => keep q (.outside (by omega) (by omega)))
  refine ⟨z,⟨back,setup,next,mem.prefix a.pairs⟩,
    pick.regs.trans out.regs (by decide) (by decide),mem,?_⟩
  have hashInput : ShrincsGolf.Riscv.hashInput (FoldRound.ready u) = query l i ys p st n x :=
    packet
  have ask := hash_calls h op mode valid
  rw [hashInput] at ask
  exact (steps_calls h (select.trans pack)).trans (ask.trans (steps_calls h tail))
theorem loop_calls (hc : Half.Layout im pc (FoldRound.body (some 0)))
    (a : Gate s pc l i ys p st n x) (bound : n ≤ (layer l.val).width - 1)
    (small : st+n < 128) (h : Hash) :
    ∃ t, Exit s t pc (ideal h l i ys p st n x) ∧
      PrefixCalls h im s t (absorbCalls h l i ys p st n x) := by
  induction n generalizing st x s with
  | zero =>
    obtain ⟨t,done,out⟩ := leave hc a
    rw [ideal_zero]
    exact ⟨t,out,steps_calls h done⟩
  | succ n ih =>
    obtain ⟨u,b,regs,mem,go⟩ := round_calls hc a (by omega) small h
    obtain ⟨t,out,run⟩ := ih b (by omega) (by omega)
    rw [ideal_step]
    exact ⟨t,⟨out.next,out.live,regs.trans out.regs (fun _ x => x) (fun _ x => x),
      mem.trans out.mem⟩,go.trans run⟩

variable {u : MachineState} {v : Draw.Entry l.val} {g : Tier}

def requests (h : Hash) (s : MachineState) (l : Fin 4) (v : Draw.Entry l.val)
    (i : Fin 9) (ys : Ends) :=
  absorbCalls h l i ys (address s l i) (start l v i) (digit l v i) (markNode s l i)
theorem turn_calls (a : Live s u l v g i.val ys) (lo : g.head.val ≤ i.val) (hi : i.val < g.stop)
    (h : Hash) :
    ∃ z, Frame u z l i.val (i.val+1) ∧ Live s z l v g (i.val+1) (appendEnd h s l v i ys) ∧
      PrefixCalls h image u z (requests h s l v i ys) := by
  obtain ⟨t,first,b⟩ := prepare a lo hi
  obtain ⟨_,bound,_,small⟩ := endpoint a.toControl i
  obtain ⟨w,out,run⟩ := loop_calls (loopAt g) b.gate bound small h
  have r := returned b out
  obtain ⟨z,last,saved⟩ := store r.pc ((r.regs .x25 (by decide)).trans a.pos)
    ((r.regs .x3 (by decide)).trans a.limit) r.live
  obtain ⟨fr,ready⟩ := advance a lo r saved
  refine ⟨z,fr,ready,?_⟩
  simpa only [requests,List.nil_append,List.append_nil] using
    (steps_calls h first).trans (run.trans (steps_calls h last))

#print axioms round_calls
#print axioms loop_calls
#print axioms turn_calls
end Alias29.U2752.Verifier.Absorb

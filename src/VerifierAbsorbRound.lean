import VerifierAbsorbMemory

/-! A nonempty absorbing digit selects its pair by the descending
halfword index. Evaluate the actual one-block call and return to
the selector's back edge with the updated live node. -/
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

def rowPtr (l : Fin 4) (i : Fin 9) := Half.rowAddress selectorBase l i
def loopScratch := .x10 :: FoldRound.clobber

def query (l : Fin 4) (i : Fin 9) (ys : Ends) (p : Address) (st n : Nat) (x : Node) :=
  p.query st x (pair l ys ((layer l.val).schedule i n))

structure Gate (s : MachineState) (pc : Word) (l : Fin 4) (i : Fin 9)
    (ys : Ends) (p : Address) (st n : Nat) (x : Node) : Prop where
  atGate : Half.AtGate s pc
  setup : Half.Setup s selectorBase l i
  state : FoldRound.ChainState s p st n x (some (rowPtr l i))
  pairs : Prefix s p.tree ys l i

variable {im : Image} {s : MachineState} {pc : Word} {l : Fin 4} {i : Fin 9} {ys : Ends}
  {p : Address} {st n : Nat} {x : Node}

theorem round (hc : Half.Layout im pc (FoldRound.body (some 0)))
    (a : Gate s pc l i ys p st (n+1) x) (ok : n < (layer l.val).width - 1)
    (small : st + (n+1) < 128) (h : Hash) :
    let y := FoldRound.result (h (query l i ys p st n x))
    ∃ z, Gate z pc l i ys p (st+1) n y ∧ RegsPreserved loopScratch s z ∧ Keeps s z ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute im (fuel+21) s) =
        (evalWithAnswerFn h (Riscv.execute im fuel z)).charge 153 1 := by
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
    pick.regs.trans out.regs (by decide) (by decide),mem,fun fuel => ?_⟩
  have hashInput : ShrincsGolf.Riscv.hashInput (FoldRound.ready u) = query l i ys p st n x :=
    packet
  rw [show fuel+21 = fuel+11+1+7+2 by omega,select.execute,evalWithAnswerFn_map,
    pack.execute,evalWithAnswerFn_map,evaluated_hash_step h _ op mode valid,hashInput]
  change (((evalWithAnswerFn h (Riscv.execute im (fuel+11) (FoldRound.reply u answer))).charge
    (ORACLE_QUERY_RISCV_CYCLES * 1) 1).charge 7 0).charge 2 0 = _
  rw [tail.execute,evalWithAnswerFn_map,charge_charge,charge_charge,charge_charge]
  rfl

end Alias29.U2752.Verifier.Absorb

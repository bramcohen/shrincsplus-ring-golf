import SignLogA5TraceBound2752
import HT3MarksChain

/-! Saturate a retained HT3 chain. See SignLogA5ChainTrace2752.md. -/
namespace Alias29.U2752.Signer.HT3Marks.Ordered
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open Uniform2752.Asked (calls calls_bind calls_pure)
open HT3.Launch.Group (CallTrace)
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {h : Hash} {s t u : MachineState} {f d k g n : Nat} {es : List Node} {x : Node}

theorem chainSucc :
    calls h (Top.chain f d es k (n+1) x) =
      Top.stepQuery f d k es x :: calls h (Top.chain f d es (k+1) n (advance h f d k es x)) := by
  rw [Top.chain,calls_bind]
  simp only [calls_bind,calls_pure,List.append_nil]
  rfl

theorem chainLength : (calls h (Top.chain f d es k n x)).length = n := by
  induction n generalizing k x with
  | zero => rfl
  | succ n ih => rw [chainSucc,List.length_cons,ih]

theorem roundSublist (a : AtMark s f d k es x) (hf : f < 412) (hd : d < 22)
    (hk : k < LeafMark.last d) (h : Hash) :
    [Top.stepQuery f d k es x].Sublist (asked h s (Retained.price d k)) := by
  obtain ⟨v,path,pc,ports,st,ctx,pkt,_⟩ := prepare a hf hd hk h
  have small : k < 128 := by unfold LeafMark.last at hk; split at hk <;> omega
  obtain ⟨w,run,_⟩ := answer_packet pc ports st ctx pkt hd small h
  obtain ⟨z,prep,_,op,p,valid,input,_⟩ := header_tree pc ports
  have q : hashInput z = Top.stepQuery f d k es x :=
    input.trans (pkt.query ctx.baseReg st ctx.tree small)
  have trace := CallTrace.single prep op p.mode valid q run (by decide)
  rw [show Retained.price d k = 6 + (2 + Retained.extra d k) + 19 by
    unfold Retained.price; omega,splitAt path,readout trace]
  exact List.sublist_append_right _ _

theorem suffixSublist (a : AtMark s f d k es x) (hf : f < 412) (hd : d < 22)
    (h : Hash) (stop : k+n = LeafMark.last d) :
    (calls h (Top.chain f d es k n x)).Sublist
      (asked h s (Fold.total (Retained.price d) k n + 15)) := by
  induction n generalizing s k x with
  | zero => exact List.nil_sublist _
  | succ n ih =>
    obtain ⟨v,range,next,_⟩ := round a hf hd (by omega) h
    have left := roundSublist a hf hd (by omega) h
    have right := ih next (by omega)
    rw [chainSucc,Fold.total,Nat.add_assoc,splitAt range.trace]
    exact left.append right

theorem chainTrace (q : LeafAll.Chain .sign h s u f g d t)
    (hf : f < 412) (hd : d < 22) (ctx : Context t f d es)
    (node : NodeRegs t .x13 .x14 .x15 x) :
    CallTrace .sign h t u (LeafAll.instr .sign d)
      (calls h (Top.chain f d es 0 (Top.width d - 1) x)) := by
  have inc := suffixSublist ⟨q.ready,ctx,node⟩ hf hd h (Nat.zero_add _)
  have cost : Fold.total (Retained.price d) 0 (LeafMark.last d) + 15 =
      LeafAll.instr .sign d := by
    rw [LeafAll.instr,dif_pos hd]
    exact Retained.prices ⟨d,hd⟩
  rw [cost] at inc
  rw [← HT3Disclose.last_eq]
  exact saturated q.body inc chainLength

#print axioms chainSucc
#print axioms chainLength
#print axioms roundSublist
#print axioms suffixSublist
#print axioms chainTrace
end Alias29.U2752.Signer.HT3Marks.Ordered

import SignLogHT3LeafPart2752
import HT3MarksChain

/-! Ordered calls through one retained chain, as in SignLogHT3LeafSeek2752. -/
namespace Alias29.U2752.SignerLog.LeafSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark Signer.HT3Marks
open Uniform2752.Asked (calls calls_bind calls_pure)
open HT3.Launch.Group (CallTrace)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000

variable {s t u : MachineState} {f d k n : Nat} {x : Node} {es : List Node} {h : Hash}

theorem packet_calls (pc : s.pc = Mode.header .sign) (ports : Ports s)
    (st : s.getReg .x29 = BitVec.ofNat 64 k) (ctx : Context s f d es)
    (pkt : Packet s x (pair d k es)) (hd : d < 22) (hk : k < 128) (h : Hash) :
    ∃ t, Part h s t 19 [Top.stepQuery f d k es x] := by
  obtain ⟨u,su,_,op,p,valid,query,_,_⟩ := header_tree pc ports
  obtain ⟨t,run,_⟩ := answer_packet pc ports st ctx pkt hd hk h
  rw [pkt.query ctx.baseReg st ctx.tree hk] at query
  have one := (CallTrace.single su op p.mode valid query run (by decide)).path 0
  rw [Nat.zero_add] at one
  refine ⟨t,⟨_,_,run⟩,?_⟩
  unfold actual
  rw [one]
  exact List.Sublist.refl _

theorem round_calls (a : AtMark s f d k es x) (hf : f < 412) (hd : d < 22)
    (hk : k < LeafMark.last d) (h : Hash) :
    ∃ t, Part h s t (Retained.price d k) [Top.stepQuery f d k es x] ∧
      AtMark t f d (k+1) es (advance h f d k es x) := by
  obtain ⟨u,path,pc,ports,st,ctx,pkt,_⟩ := prepare a hf hd hk h
  have limit : k < 128 := by unfold LeafMark.last at hk; split at hk <;> omega
  obtain ⟨t,ut⟩ := packet_calls pc ports st ctx pkt hd limit h
  have part := Part.before path ut
  rw [show 6 + (2 + Retained.extra d k) + 19 = Retained.price d k by
    unfold Retained.price; omega] at part
  obtain ⟨v,range,next,_⟩ := Signer.HT3Marks.round a hf hd hk h
  have eq := part.run.unique range.trace
  subst v
  exact ⟨t,part,next⟩

theorem suffix_calls (a : AtMark s f d k es x) (hf : f < 412) (hd : d < 22)
    (h : Hash) (stop : k+n = LeafMark.last d) :
    ∃ t, Part h s t (Fold.total (Retained.price d) k n + 15)
      (calls h (Top.chain f d es k n x)) := by
  induction n generalizing s k x with
  | zero =>
    rw [Nat.add_zero] at stop
    subst k
    obtain ⟨t,range,_⟩ := terminal a hf hd h
    rw [Top.chain,calls_pure]
    exact ⟨t,Part.empty range.trace⟩
  | succ n ih =>
    obtain ⟨u,su,next⟩ := round_calls a hf hd (by omega) h
    obtain ⟨t,ut⟩ := ih next (by omega)
    refine ⟨t,?_⟩
    simp only [Top.chain,calls_bind,calls_pure,List.append_nil]
    rw [Fold.total,Nat.add_assoc]
    exact su.trans ut

theorem chain_calls (q : LeafAll.Chain .sign h s u f n d t)
    (hf : f < 412) (hd : d < 22) (ctx : Context t f d es)
    (node : NodeRegs t .x13 .x14 .x15 x) :
    Part h s u (22+46*n + LeafAll.instr .sign d)
      (calls h (Top.chain f d es 0 (Top.width d - 1) x)) := by
  obtain ⟨v,part⟩ := suffix_calls ⟨q.ready,ctx,node⟩ hf hd h (Nat.zero_add _)
  have cost : Fold.total (Retained.price d) 0 (LeafMark.last d) + 15 =
      LeafAll.instr .sign d := by
    rw [LeafAll.instr, dif_pos hd]
    exact Retained.prices ⟨d,hd⟩
  rw [cost] at part
  have body : Retained.Trace h t u (LeafAll.instr .sign d) := ⟨_,_,q.body⟩
  have eq := part.run.unique body
  subst v
  rw [← Signer.HT3Disclose.last_eq]
  exact Part.before ⟨_,_,LeafAll.steps q.setupRun⟩ part

#print axioms packet_calls
#print axioms round_calls
#print axioms suffix_calls
#print axioms chain_calls
end Alias29.U2752.SignerLog.LeafSeek

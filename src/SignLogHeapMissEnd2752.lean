import SignLogHeapRootOffer2752
import SignLogOfferEnter2752
import SignLogStoppedZero2752
import SignLogRetryLower2752
import SignLogTraceReplay2752

/-!
A heap miss continued to its true endpoint (`SignLogHeapBounded2752.md` §6, "At true
endpoints use Issue.end_unique", the miss case).

* `steps_trace`: a run of ordinary steps that is also a prefix of the stopped interpreter has
  the empty request list.
* `Row.stopped_zero_steps`: `Row.stopped_zero` with its four ordinary steps, hence
  `Row.stopped_zero_trace` with the empty list.
* `miss_end`: from the heap search's miss label (`LogHeads.missPC l`), with the control word
  `x3 = 0xb2000` and the return word `[0xb2000] = resultPC l`, seven steps with no request reach
  a state at the failure label `Attached.missPC l`, an endpoint of `stop l`; the stack register
  and all memory are kept.
* `miss_complete`: a prefix `s → t` with list `qs` ending at the miss label extends to a prefix
  `s → z` of length `n + 7` with the same list, ending at that endpoint.
* `miss_unique`: two such complete runs from one state under one hash have the same end
  state, length and list (`end_unique`).

The control and return words are caller premises, as the note asks; they hold at the
setup of every search (`ctrl` and `ra` of `Offers.miss`). No other hypotheses.
-/

namespace Alias29.U2752.SignerLog.Refusal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

open Alias29.U2752.SignerLog.Scan.TargetStages (stop)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix Endpoint ownerStop)

theorem steps_trace {h : Hash} {cut : MachineState → Prop} {s t : MachineState} {n c : ℕ}
    (run : Steps image s n c t) (pre : Prefix image h cut s t n) :
    TracePrefix h cut s t n [] := by
  induction run with
  | refl => exact Scan.TargetStages.Issue.TracePrefix.refl
  | @step s u t i k c op act tail ih =>
    have go : ¬ cut s := by
      intro hc
      have e := pre 0
      rw [Scan.TargetStages.Issue.Endpoint.observe_eq (Or.inl hc)] at e
      have := congrArg Prod.snd e
      simp only at this
      omega
    have a : Prefix image h cut s u 1 := Scan.TargetStages.Issue.Prefix.ordinary go op act
    have b : Prefix image h cut u t k := Scan.TargetStages.Issue.Prefix.cancel a pre
    have tr := (Scan.TargetStages.Issue.TracePrefix.ordinary (h := h) go op act).trans (ih b)
    rw [Nat.add_comm 1 k,List.nil_append] at tr
    exact tr

private theorem zero_at₂ (r : Row) :
    CodeAt image r.caller [0x00400313,0x00651463] ∧
      CodeAt image (r.caller + 12) [0x00051463] := by
  cases r <;> constructor <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem zero_jump₂ (r : Row) (s : MachineState) (pc : s.pc = r.caller + 16) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = r.failure ∧ (∀ i, t.getReg i = s.getReg i) ∧
      t.mem = s.mem ∧ (∀ x, t.getMem x = s.getMem x) := by
  cases r with
  | ht0 => exact Log.to_branch s pc
  | ht1 | ht2 =>
    exact Log.site (CodeAt.of_take (by decide) (by decide) (by decide) rfl) (by decide) rfl
      ⟨rfl,rfl⟩ (fun i => by cases i <;> rfl) rfl rfl s pc
  | owner4 => exact Log.to_owner₁ s pc
  | owner5 => exact Log.to_owner₂ s pc
  | owner6 => exact Log.to_owner₃ s pc

theorem Row.stopped_zero_steps (h : Hash) (r : Row) (s : MachineState) (pc : s.pc = r.caller)
    (zero : s.getReg .x10 = 0) :
    ∃ t c, Steps image s 4 c t ∧ Prefix image h r.test s t 4 ∧ t.pc = r.failure ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ q, t.getMem q = s.getMem q := by
  let u := (s.setReg .x6 4).setPC (r.caller + 4)
  let v := u.setPC (r.caller + 12)
  let y := v.setPC (r.caller + 16)
  obtain ⟨first,last⟩ := zero_at₂ r
  have li : fetch image s = some (.base (.ADDI .x6 .x0 4)) :=
    (CodeAt.fetch first _ pc).trans rfl
  have four : ordinaryStep s (.base (.ADDI .x6 .x0 4)) = some u := by
    change some ((s.setReg .x6 4).setPC (s.pc + 4)) = _
    rw [pc]
  have check4 : fetch image u = some (.base (.BNE .x10 .x6 8)) :=
    (CodeAt.fetch_at first 1 _ rfl u rfl).trans rfl
  have skip : ordinaryStep u (.base (.BNE .x10 .x6 8)) = some v := by
    have z : u.getReg .x10 = 0 := zero
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,z]
    change some (u.setPC (r.caller + 4 + 8)) = _
    rw [BitVec.add_assoc]
    rfl
  have check0 : fetch image v = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch last v rfl).trans rfl
  have take : ordinaryStep v (.base (.BNE .x10 .x0 8)) = some y := by
    have z : v.getReg .x10 = 0 := zero
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,z]
    change some (v.setPC (r.caller + 12 + 4)) = _
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨t,step,done,regs,_,mem⟩ := zero_jump₂ r y rfl
  have a : Prefix image h r.test s u 1 := Scan.TargetStages.Issue.Prefix.ordinary (r.away s (.inl pc)) li four
  have b : Prefix image h r.test u v 1 :=
    Scan.TargetStages.Issue.Prefix.ordinary (r.away u (.inr (.inl rfl))) check4 skip
  have c : Prefix image h r.test v y 1 :=
    Scan.TargetStages.Issue.Prefix.ordinary (r.away v (.inr (.inr (.inl rfl)))) check0 take
  have d : Prefix image h r.test y t 1 :=
    ordinary_one (r.away y (.inr (.inr (.inr rfl)))) step
  exact ⟨t,_,.step li four (.step check4 skip (.step check0 take step)),
    ((a.trans b).trans c).trans d,done,regs .x2,mem⟩

theorem Row.stopped_zero_trace (h : Hash) (r : Row) (s : MachineState) (pc : s.pc = r.caller)
    (zero : s.getReg .x10 = 0) :
    ∃ t, Prefix image h r.test s t 4 ∧ TracePrefix h r.test s t 4 [] ∧ t.pc = r.failure ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ q, t.getMem q = s.getMem q := by
  obtain ⟨t,c,run,pre,done,x2,mem⟩ := Row.stopped_zero_steps h r s pc zero
  exact ⟨t,pre,steps_trace run pre,done,x2,mem⟩

end Alias29.U2752.SignerLog.Refusal

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer resultPC)
open Alias29.U2752.SignerLog.Scan.TargetStages (stop)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix Endpoint)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

variable {l : Layer} {h : Hash} {s t : MachineState}

theorem miss_end (h : Hash) (pc : t.pc = LogHeads.missPC l) (ctrl : t.getReg .x3 = 0xb2000)
    (ra : t.getMem 0xb2000 = resultPC l) :
    ∃ z, Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) t z 7 ∧ TracePrefix h (SignerLog.Scan.TargetStages.stop l) t z 7 [] ∧
      Endpoint SignerLog.image (SignerLog.Scan.TargetStages.stop l) z ∧ z.pc = Signer.Scan.Attached.missPC l ∧
      z.getReg .x2 = t.getReg .x2 := by
  obtain ⟨u,p1,t1,upc,ux10,ux2,_⟩ :=
    SignerLog.Scan.Offers.miss (l := l) h (pc.trans (missPC_eq l)) ctrl ra
  have caller : u.pc = (SignerLog.Scan.lowerRow l).caller := upc.trans (by cases l <;> rfl)
  obtain ⟨z,p2,t2,zpc,zx2,_⟩ :=
    SignerLog.Refusal.Row.stopped_zero_trace h (SignerLog.Scan.lowerRow l) u caller ux10
  have te : (SignerLog.Scan.lowerRow l).test = SignerLog.Scan.TargetStages.stop l := by cases l <;> rfl
  rw [te] at p2 t2
  have miss : z.pc = Signer.Scan.Attached.missPC l := zpc.trans (by cases l <;> rfl)
  refine ⟨z,p1.trans p2,?_,.inl (.inr (.inl miss)),miss,zx2.trans ux2⟩
  have := t1.trans t2
  simpa using this

theorem miss_complete {n : ℕ} {qs : List Query} (pre : Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t n)
    (tr : TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t n qs) (pc : t.pc = LogHeads.missPC l)
    (ctrl : t.getReg .x3 = 0xb2000) (ra : t.getMem 0xb2000 = resultPC l) :
    ∃ z, Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s z (n + 7) ∧ TracePrefix h (SignerLog.Scan.TargetStages.stop l) s z (n + 7) qs ∧
      Endpoint SignerLog.image (SignerLog.Scan.TargetStages.stop l) z ∧ z.pc = Signer.Scan.Attached.missPC l := by
  obtain ⟨z,p,q,e,zpc,_⟩ := miss_end (l := l) h pc ctrl ra
  have := tr.trans q
  rw [List.append_nil] at this
  exact ⟨z,pre.trans p,this,e,zpc⟩

theorem miss_unique {t₁ t₂ : MachineState} {n₁ n₂ : ℕ} {qs₁ qs₂ : List Query}
    (pre₁ : Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t₁ n₁) (tr₁ : TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t₁ n₁ qs₁)
    (pc₁ : t₁.pc = LogHeads.missPC l) (ctrl₁ : t₁.getReg .x3 = 0xb2000)
    (ra₁ : t₁.getMem 0xb2000 = resultPC l)
    (pre₂ : Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t₂ n₂) (tr₂ : TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t₂ n₂ qs₂)
    (pc₂ : t₂.pc = LogHeads.missPC l) (ctrl₂ : t₂.getReg .x3 = 0xb2000)
    (ra₂ : t₂.getMem 0xb2000 = resultPC l) :
    ∃ z, Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s z (n₁ + 7) ∧ TracePrefix h (SignerLog.Scan.TargetStages.stop l) s z (n₁ + 7) qs₁ ∧
      Endpoint SignerLog.image (SignerLog.Scan.TargetStages.stop l) z ∧ n₁ = n₂ ∧ qs₁ = qs₂ := by
  obtain ⟨z₁,p₁,q₁,e₁,_⟩ := miss_complete pre₁ tr₁ pc₁ ctrl₁ ra₁
  obtain ⟨z₂,p₂,q₂,e₂,_⟩ := miss_complete pre₂ tr₂ pc₂ ctrl₂ ra₂
  obtain ⟨_,len,lst⟩ := SignerLog.Scan.TargetStages.Issue.end_unique p₁ e₁ p₂ e₂ q₁ q₂
  exact ⟨z₁,p₁,q₁,e₁,by omega,lst⟩

#print axioms miss_end
#print axioms miss_complete
#print axioms miss_unique
end Alias29.U2752.LogHeap.Logical

import SignLogHeapTip2752
import SignLogLinear2752
import SignLogCapBuilder2752
/-! See docs/reduction/SignLogOfferLoop2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
open Uniform2752.Digest (Place)
open LowerFrames (start base seekPC length joins resumePC)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {s t u old decoded : MachineState} {l : Layer} {n b : ℕ} {p : Place}

theorem ports_prefix (h : Hash) (pc : s.pc = resumePC l) :
    ∃ t, Prefix image h (stop l) s t 10 ∧ TracePrefix h (stop l) s t 10 [] ∧
      Ports l s t := by
  obtain ⟨t,run,port⟩ := ports_run (port_at l) pc
  obtain ⟨steps,trace⟩ := (linear_prefix l (port_at l) (n := 10) (by cases l <;> rfl)
    (by cases l <;> decide) (by cases l <;> decide) (by cases l <;> decide) pc run).sound h
  exact ⟨t,steps,trace,port⟩

def setupCost (l : Layer) := 403 + 74 * length l + (13 + (18 * joins l + 6))

theorem setup_prefix_avoiding {cut : MachineState → Prop} (h : Hash) (port : Ports l s t)
    (init : ∀ v : MachineState, (LowerFrames.start l).toNat ≤ v.pc.toNat →
      v.pc.toNat < (LowerFrames.start l).toNat + 4 * (LogHeap.words l).length → ¬ cut v)
    (seek : ∀ v : MachineState, (seekPC l).toNat ≤ v.pc.toNat →
      v.pc.toNat < (seekPC l).toNat + 4 * (LogHeap.Seek.words l).length → ¬ cut v)
    (clear : ∀ v : MachineState, 0x3be8 ≤ v.pc.toNat → v.pc.toNat < 0x3c18 → ¬ cut v) :
    ∃ u k c, Steps image t k c u ∧ k ≤ c ∧ c ≤ setupCost l ∧
      Prefix image h cut t u k ∧ TracePrefix h cut t u k [] ∧ LogHeap.First l s u := by
  obtain ⟨r,k,c,run,q,kc,cc,exit⟩ :=
    LogHeap.install (LogHeap.installed l) LogHeads.clearSite port.pc init clear
  obtain ⟨u,walk,y,first,mem⟩ := LogHeap.first_run (LogHeap.Seek.installed l) seek port exit
  obtain ⟨a,d⟩ := q.sound h
  obtain ⟨f,g⟩ := y.sound h
  exact ⟨u,_,_,run.trans walk,Nat.add_le_add_right kc _,Nat.add_le_add_right cc _,
    a.trans f,d.trans g,first⟩

theorem setup_prefix (h : Hash) (port : Ports l s t) :
    ∃ u k c, Steps image t k c u ∧ k ≤ c ∧ c ≤ setupCost l ∧
      Prefix image h (stop l) t u k ∧ TracePrefix h (stop l) t u k [] ∧
      LogHeap.First l s u := by
  have one : ∀ v : MachineState, (LowerFrames.start l).toNat ≤ v.pc.toNat →
      v.pc.toNat < (LowerFrames.start l).toNat + 4 * (LogHeap.words l).length → ¬ stop l v := by
    intro v lo hi
    rw [LogHeap.code_length] at hi
    have band := And.intro lo hi
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  have two : ∀ v : MachineState, (seekPC l).toNat ≤ v.pc.toNat →
      v.pc.toNat < (seekPC l).toNat + 4 * (LogHeap.Seek.words l).length → ¬ stop l v := by
    intro v lo hi
    have band := And.intro lo hi
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  have free : ∀ v : MachineState, 0x3be8 ≤ v.pc.toNat → v.pc.toNat < 0x3c18 → ¬ stop l v := by
    intro v lo hi
    have band := And.intro lo hi
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  exact setup_prefix_avoiding h port one two free

#print axioms setup_prefix_avoiding

end Alias29.U2752.SignerLog.Scan.PathWindow

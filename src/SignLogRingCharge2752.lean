import SignLogRingWindow2752

/-! Preserve both the stopped interpreter prefix and the termination
charge for ordinary row fragments. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan.RingRows (Port answer)
open Issue (Prefix ownerStop)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

structure Charge (h : Hash) (s t : MachineState) (b o : ℕ) : Prop where
  segment : ∀ post : MachineState → Prop, post t → FixedSegment image h post s b o
  prefixRun : ∃ n, Prefix image h ownerStop s t n ∧ n ≤ b+o

variable {s t u : MachineState} {h : Hash} {b c d o n : ℕ}

theorem Charge.trans (a : Charge h s t b o) (z : Charge h t u c d) :
    Charge h s u (b+c) (o+d) := by
  constructor
  · intro post ok
    refine (a.segment (fun x => t = x) rfl).bind ?_
    rintro _ rfl
    exact z.segment post ok
  · obtain ⟨i,x,le⟩ := a.prefixRun
    obtain ⟨j,y,le'⟩ := z.prefixRun
    exact ⟨_,x.trans y,by omega⟩

theorem Charge.weaken (a : Charge h s t b o) (more : o ≤ d) : Charge h s t b d := by
  obtain ⟨i,x,le⟩ := a.prefixRun
  exact ⟨fun p ok => (a.segment p ok).weaken le_rfl more,i,x,by omega⟩

theorem Charge.ordinary (h : Hash) (run : Steps Signer.image s n c t)
    (low : 0x6a8c ≤ s.pc.toNat) (high : s.pc.toNat ≤ 0x6cf8) (lim : n ≤ 40) (le : n ≤ c) :
    Charge h s t 0 c := by
  obtain ⟨path,pre⟩ := short_run h run low (by omega) lim
  exact ⟨fun post ok => .steps path (.next ok),n,pre,by omega⟩

theorem Charge.steps (h : Hash) (run : Steps Signer.image s n n t)
    (low : 0x6a8c ≤ s.pc.toNat) (high : s.pc.toNat ≤ 0x6cf8) (lim : n ≤ 40) :
    Charge h s t 0 n := by
  obtain ⟨path,pre⟩ := short_run h run low (by omega) lim
  exact ⟨fun post ok => .steps path (.next ok),n,pre,by omega⟩

theorem Charge.hash (h : Hash) (op : fetch Signer.image s = some (.base .ECALL))
    (port : Port s) (here : Direct.inside window s.pc) :
    Charge h s (answer h s) 1 0 := by
  have same := (Direct.fetched verified here op).1
  have go : ¬ ownerStop s := by
    rintro (e|e) <;> rw [e] at here <;> exact absurd here (by decide)
  have valid : hashArgumentsValid s = true := by
    rw [hashArgumentsValid,port.input,port.len,port.output]
    decide
  have one : (hashInput s).blocks = 1 := by rw [hashInput,port.len]; rfl
  refine ⟨?_,1,Prefix.hash go same port.mode valid,le_rfl⟩
  intro post ok
  have tail : FixedSegment image h post (answer h s) 0 0 := .next ok
  have result := FixedSegment.hash same port.mode valid tail
  rw [one] at result
  exact result

#print axioms Charge.trans
#print axioms Charge.weaken
#print axioms Charge.ordinary
#print axioms Charge.steps
#print axioms Charge.hash
end Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow

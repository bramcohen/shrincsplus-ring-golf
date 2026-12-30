import SignLogA5ReachInstall2752

/-! Strong induction on remaining owner costs. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {h : Hash} {s t : MachineState} {b o B O : ℕ}

theorem Charge.raiseBoth (a : Charge h s t b o) (hb : b ≤ B) (ho : o ≤ O) :
    Charge h s t B O := by
  obtain ⟨n,path,cap⟩ := a.prefixRun
  exact ⟨fun post ok => (a.segment post ok).weaken hb ho,n,path,by omega⟩

def Spends (h : Hash) (I : ℕ → ℕ → MachineState → Prop) (endAt : MachineState → Prop) :=
  ∀ b o x, I b o x → ∃ y c d, Charge h x y c d ∧
    ((endAt y ∧ c ≤ b ∧ d ≤ o) ∨
     ∃ b' o', I b' o' y ∧ c+b' ≤ b ∧ d+o' ≤ o ∧ b'+o' < b+o)

theorem Spends.finish {I : ℕ → ℕ → MachineState → Prop} {endAt : MachineState → Prop}
    (step : Spends h I endAt) (init : I b o s) :
    ∃ y, Charge h s y b o ∧ endAt y := by
  obtain ⟨y,c,d,run,stop|more⟩ := step b o s init
  · exact ⟨y,run.raiseBoth stop.2.1 stop.2.2,stop.1⟩
  obtain ⟨b',o',next,hb,ho,lt⟩ := more
  obtain ⟨z,tail,done⟩ := Spends.finish step next
  exact ⟨z,(run.trans tail).raiseBoth hb ho,done⟩
termination_by b + o

#print axioms Charge.raiseBoth
#print axioms Spends.finish
end Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow

import SignLogCapMenuRun2752
import MenuChainHash2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Menu.Chain
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
def rank (p : Word) : Nat :=
  if p.toNat < 0x7028 ∨ 0x7164 ≤ p.toNat then 0
  else if p.toNat < 0x70d8 then 7 + (0x70d8-p.toNat)/4
  else if p.toNat ≤ 0x713c then 7 + (0x713c-p.toNat)/4
  else (0x7164-p.toNat)/4

def edge (p t : Word) := decide (rank p ≤ 1 + rank t)

def preserves (p : Word) : Micro → Bool
  | .alu .. | .load .. | .store .. => edge p (p+4)
  | .branch _ _ _ off => edge p (p+off) && edge p (p+4)
  | .jal _ off => edge p (p+off)
  | .jalr .. => decide (rank p ≤ 1)

def verify (p : Word) (i : Instruction) :=
  if isEcall i then edge p (p+4) else (classify i).any (preserves p)

def region : Direct.Windows := [(0x7028,32),(0x70a8,12),(0x70d8,15),(0x7114,10),(0x713c,10)]

private theorem pairStart : Direct.valid verify (0x7028,32) := by decide +kernel
private theorem pairEnd : Direct.valid verify (0x70a8,12) := by decide +kernel
private theorem unaryStart : Direct.valid verify (0x70d8,15) := by decide +kernel
private theorem unaryEnd : Direct.valid verify (0x7114,10) := by decide +kernel
private theorem routing : Direct.valid verify (0x713c,10) := by decide +kernel

theorem region_ok : region.all (Direct.valid verify) := by
  simp only [region,List.all_cons,List.all_nil,pairStart,pairEnd,unaryStart,unaryEnd,routing]
  rfl

theorem inside {p : Word} (positive : 0 < rank p) : Direct.inside region p := by
  unfold rank at positive
  simp only [Direct.inside,region,List.any_cons,List.any_nil,Bool.or_eq_true,decide_eq_true_eq]
  split at positive <;> omega

theorem avoid {s : MachineState} (positive : 0 < rank s.pc) : ¬ ownerStop s := by
  rintro (eq|eq) <;> rw [eq] at positive <;> exact absurd positive (by decide)

private theorem move {s t : MachineState} {m : Micro} (ok : preserves s.pc m)
    (step : m.exec s = some t) : rank s.pc ≤ 1 + rank t.pc := by
  cases m <;> simp only [preserves,edge,Bool.and_eq_true,decide_eq_true_eq] at ok <;>
    simp only [Micro.exec,Option.some.injEq] at step
  case alu => subst t; exact ok
  case load =>
    split at step
    · cases step; exact ok
    · contradiction
  case store =>
    split at step
    · cases step; exact ok
    · contradiction
  case branch =>
    subst t
    split
    · exact ok.1
    · exact ok.2
  case jal => subst t; exact ok
  case jalr => omega

theorem ordinary {s t : MachineState} {i : Instruction} (positive : 0 < rank s.pc)
    (op : fetch Signer.image s = some i) (step : ordinaryStep s i = some t) :
    fetch image s = some i ∧ rank s.pc ≤ 1 + rank t.pc := by
  obtain ⟨same,check⟩ := Direct.fetched region_ok (inside positive) op
  refine ⟨same,?_⟩
  unfold verify at check
  split at check
  next e => exact absurd (isEcall_eq e) (ordinaryStep_ne_ecall step)
  next =>
    cases typ : classify i with
    | none => simp [typ] at check
    | some m =>
      rw [classify_sound typ] at step
      exact move (by simpa [typ] using check) step
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
variable {s t : MachineState} {n b c : Nat} {h : Hash}

theorem by_steps (h : Hash) (run : Steps Signer.image s n c t) (limit : n ≤ rank s.pc) :
    Prefix image h ownerStop s t n ∧ rank s.pc ≤ n + rank t.pc := by
  induction run with
  | refl => exact ⟨Prefix.refl,by omega⟩
  | @step s u t i k d op step tail ih =>
    have pos : 0 < rank s.pc := by omega
    obtain ⟨same,bound⟩ := ordinary pos op step
    obtain ⟨pre,remain⟩ := ih (by omega)
    refine ⟨?_,by omega⟩
    rw [Nat.add_comm k 1]
    exact (Prefix.ordinary (avoid pos) same step).trans pre

theorem by_path (run : Signer.MenuChain.Path h s n b c t) (limit : n ≤ rank s.pc) :
    Prefix image h ownerStop s t n ∧ rank s.pc ≤ n + rank t.pc := by
  induction run with
  | steps part => exact by_steps h part limit
  | @request s op mode valid one =>
    have pos : 0 < rank s.pc := limit
    obtain ⟨same,check⟩ := Direct.fetched region_ok (inside pos) op
    refine ⟨Prefix.hash (avoid pos) same mode valid,?_⟩
    change rank s.pc ≤ 1 + rank (s.pc+4)
    exact of_decide_eq_true (show edge s.pc (s.pc+4) = true from check)
  | trans first last ih jh =>
    obtain ⟨pre,a⟩ := ih (by omega)
    obtain ⟨post,bound⟩ := jh (by omega)
    exact ⟨pre.trans post,by omega⟩
end

end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Menu.Chain

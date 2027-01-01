import SignLogCapMenuRank2752
import MenuChainHash2752

/-! See docs/reduction/SignLogCapChildMenu2752.md, "Keeping the existing chain witnesses". -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Menu.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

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

end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Menu.Chain

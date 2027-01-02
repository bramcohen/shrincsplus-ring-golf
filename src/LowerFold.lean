import LowerFoldLoad

/-! The lower signer pairs are selected from already available
endpoints and installed into x15 and the high half of the packet. -/
namespace Alias29.U2752.LowerFold
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer (image)
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

abbrev Pair (l : Layer) (i k : Nat) (s t : MachineState) :=
  Loaded l s t (firstIndex l i k)

theorem run {l : Layer} {s : MachineState} (i k : Nat) (hi : i < 9) (hk : k < rounds l)
    (hp : s.pc = start l) (chain : s.getReg .x9 = w (plain l+i)) (step : s.getReg .x29 = w k)
    (input : s.getReg .x10 = 0x2000) (ends : s.getReg .x28 = 0x6000) :
    ∃ t, Steps image s (steps l i k) (cycles l i k) t ∧ t.pc = finish l ∧
      RegsPreserved [.x15,.x20,.x21,.x22] s t ∧
      (∀ a : Word, a.toNat < 0x2020 ∨ 0x2040 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      Pair l i k s t := by
  have control := route hp
  rw [chain,step] at control
  change Routed l s (choice l i k) at control
  obtain ⟨u,su,pu,pick,ru,mu⟩ := control
  obtain ⟨chosen,_,_,prior,_⟩ := selected hi hk
  rw [chosen] at pick
  have small : firstIndex l i k < 22 := by
    have h : plain l ≤ 13 := by cases l <;> decide
    omega
  obtain ⟨t,ut,pt,pair⟩ := load_pair pu ((ru _ (by decide)).trans input)
    ((ru _ (by decide)).trans ends) pick small
  have regs : RegsPreserved changed s t := by
    intro r hr
    exact (pair.regs r hr).trans (ru r (by simp [changed] at hr; simp [temp,hr]))
  have mem (a : Word) (ha : a.toNat < 0x2020 ∨ 0x2040 ≤ a.toNat) : t.getMem a = s.getMem a :=
    (pair.frame a ha).trans (mu a)
  refine ⟨t,su.trans ut,pt,regs,mem,?_,?_,?_,?_,?_,regs,mem⟩
  · simp only [pair.mask,combined,firstHigh,mu,ru .x15 (by decide)]
  · rw [pair.left0,mu]
  · rw [pair.left1,mu]
  · rw [pair.right0,mu]
  · rw [pair.right1,mu]

end Alias29.U2752.LowerFold

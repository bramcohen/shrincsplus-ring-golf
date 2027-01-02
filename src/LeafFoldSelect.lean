import LeafFoldSchedule
import LeafFoldLoad

/-! Selector and operand loads on both images. The two indices used
below are the absorbing ordinal and the increasing chain step. -/

namespace Alias29.U2752.LeafMark.Fold
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 900000

def steps (i : Fin 9) (k : Nat) := (choice i k).steps + loadSteps (firstIndex i k)
def cycles (i : Fin 9) (k : Nat) := (choice i k).cycles + (loadSteps (firstIndex i k) + 3)

theorem cost (i : Fin 9) {k : Nat} (hk : k < 42) :
    steps i k ≤ 45 ∧ cycles i k ≤ 51 := by
  obtain ⟨_, hs, hc⟩ := selected i hk
  unfold steps cycles loadSteps
  split <;> omega

theorem select_pair {s : MachineState} {m : Mode} (i : Fin 9) {k : Nat} (hk : k < 42)
    (pc : s.pc = m.test + 12) (digit : s.getReg .x9 = BitVec.ofNat 64 (13+i.val))
    (step : s.getReg .x29 = BitVec.ofNat 64 k) (dst : s.getReg .x10 = 0x2000)
    (base : s.getReg .x28 = 0x6000) :
    ∃ t, Steps m.image s (steps i k) (cycles i k) t ∧ t.pc = m.header ∧
      Loaded s t (firstIndex i k) := by
  have control := route (m := m) (s := s) pc
  rw [digit, step] at control
  change Routed m s (choice i k) at control
  obtain ⟨u, su, pu, pick, ru, mu⟩ := control
  rw [(selected i hk).1] at pick
  have small : firstIndex i k < 22 := by have h := (earlier i k).1; omega
  obtain ⟨t, ut, pt, pair⟩ := load_pair pu ((ru _ (by decide)).trans dst)
    ((ru _ (by decide)).trans base) pick small
  refine ⟨_, su.trans ut, pt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [pair.mask, combined, firstHigh, mu, ru .x15 (by decide)]
  · rw [pair.left0, mu]
  · rw [pair.left1, mu]
  · rw [pair.right0, mu]
  · rw [pair.right1, mu]
  · intro r hr
    exact (pair.regs r hr).trans (ru r (by simp [changed] at hr; simp [temp, hr]))
  · exact fun a ha => (pair.frame a ha).trans (mu a)

end Alias29.U2752.LeafMark.Fold

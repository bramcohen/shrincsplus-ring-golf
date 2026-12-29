import SignLogBranch2752
import SignLogTransport2752
import SignOwnerSeek

/-! Seek, batch dispatch and partner selection for all three owner
heights. The owner full and matched labels are 150 and 90 instructions
from seek. The root and the partner loop use the shared code directly. -/

namespace Alias29.U2752.SignerLog.OwnerDispatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
open OwnerSeek (Site)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3600000

variable {base : Word} {s : MachineState}

/-- For a six-step check starting at seek, the branch at the full
label (150) also has a successor at 155. Include both successors
even though the actual full path already stops at 150. -/
private def window (base : Word) := (Signer.image.code.drop (idx base)).take 156

private theorem old (site : Site base) : CodeAt Signer.image base (window base) := by
  cases site <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem installed (site : Site base) : CodeAt image base (window base) := by
  cases site <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem covered (site : Site base) :
    Branch.covers base (window base) 6 base = true ∧
    Branch.covers base (window base) 10 (loc base 55) = true ∧
    Branch.covers base (window base) 5 (loc base 43) = true := by
  cases site <;> decide

theorem shared (site : Site base) : Shared image base :=
  .inr (.inl (by cases site <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl))

theorem seek (site : Site base) (pc : s.pc = base) (span : Span (s.getReg .x4) 64) :
    ∃ t, Steps image s (seekCost s) (seekCost s) t ∧ t.pc = loc base (OwnerSeek.seekPC s) ∧
      t.getReg .x4 = s.getReg .x4 ∧ Kept s t := by
  obtain ⟨t,steps,out⟩ := site.seek pc span
  exact ⟨t,Branch.transfer (n := 6) (old site) (installed site) steps
    (by rw [pc]; exact (covered site).1) (by unfold seekCost; split_ifs <;> decide),out⟩

theorem batch_draw (site : Site base) (pc : s.pc = loc base 55)
    (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64) :
    let k := if done s then 9 else 10
    ∃ t, Steps image s k k t ∧ t.pc = loc base (if done s then 150 else 24) ∧
      Row s t ∧ t.getReg .x16 = startAt s .x8 ∧ t.getReg .x20 = total s := by
  obtain ⟨t,steps,out⟩ := site.batch_draw pc p d
  exact ⟨t,Branch.transfer (n := 10) (old site) (installed site) steps
    (by rw [pc]; exact (covered site).2.1) (by split <;> decide),out⟩

theorem matched (site : Site base) : Matched image base 90 := by
  intro s pc valid
  obtain ⟨t,steps,out⟩ := site.matched pc valid
  exact ⟨t,Branch.transfer (n := 5) (old site) (installed site) steps
    (by rw [pc]; exact (covered site).2.2) le_rfl,out⟩

/-- Partner scan from the current cursor. The first equal label wins.
The same cost bound covers an empty or exhausted row. -/
theorem partners (site : Site base) (pc : s.pc = loc base 39)
    (frame : Span (s.getReg .x4) 64) (n : Nat) (space : Span (s.getReg .x16) (32*n))
    (endOfRow : (s.getReg .x22).toNat = (s.getReg .x16).toNat + 32*n) :
    ∃ t k, Steps image s k k t ∧ k ≤ 4*n+5 ∧
      ((Skipped s n ∧ t.pc = base ∧ Write s t (incWord s)) ∨
       ∃ i < n, Skipped s i ∧ s.getReg .x21 = label s (slot s i) ∧ t.pc = loc base 90 ∧
         Write s t (replaceWord32 (s.getMem (stateAddr s)) 1 ((slot s i + 32).truncate 32)) ∧
         t.getReg .x17 = (if s.getReg .x14 != 0 then slot s i else s.getReg .x20) ∧
         t.getReg .x18 = (if s.getReg .x14 != 0 then s.getReg .x20 else slot s i)) :=
  (shared site).partners (matched site) pc frame n space endOfRow

/-- A root with no pending cursor descends to the first left child.
The frame addresses here are the signer's owner heap addresses. -/
theorem initial_root (site : Site base) (pc : s.pc = base)
    (ptr : s.getReg .x4 = 0x101040) (ref : s.getReg .x6 = 0x101040)
    (mode : s.getReg .x7 = 0) (left : s.getWord32 (0x101040 + 16) = 0x101080)
    (step : s.getWord32 (0x101040 + 24) = 0) (cur : s.getWord32 (0x101040 + 28) = 0) :
    ∃ t, Steps image s 13 13 t ∧ t.pc = base ∧ t.getReg .x4 = 0x101080 ∧ Kept s t :=
  (shared site).initial_root pc ptr ref mode (by unfold Span; decide) left step cur

#print axioms shared
#print axioms seek
#print axioms batch_draw
#print axioms matched
#print axioms partners
#print axioms initial_root
end Alias29.U2752.SignerLog.OwnerDispatch

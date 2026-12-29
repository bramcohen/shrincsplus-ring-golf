import SignLogJoin2752
import SignLogStoppedLink2752
import SignLogMarkGate2752
import SignLogTargetTail2752

/-! See docs/reduction/SignLogBoot2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open Alias29.U2752.Signer.Scan (resumeCode resume resumed tested resumed_mem ResumeData
  Invariant Outside)
open Alias29.U2752.SignerLog.History (im)
open Alias29.U2752.SignerLog.Keys (LogInv)
open Alias29.U2752.KeygenPath (selfRunUntil)
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open Uniform2752 Uniform2752.GiveUp
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
attribute [local irreducible] SaltWire.seed SaltWire.index

def initialTape : St := ([], fun _ => 0)

def firstScan (s : MachineState) := tested (resumed s) 0

private theorem boot_at : CodeAt im 0x11cc resumeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {s z : MachineState} {h : Hash} {μ : Digest.Mark} {inv : Invariant}

theorem boot_steps (pc : s.pc = 0x11cc) (state : s.getReg .x2 = 0x18d0)
    (ix : s.getMem 0x18d0 = 0) : Steps im s 28 28 (firstScan s) := by
  have ok : resume.res.obligs s := by
    change accessValid (s.getReg .x2 + 0) 8 = true ∧
      accessValid (s.getReg .x2 + 24) 8 = true ∧ accessValid (s.getReg .x2 + 16) 8 = true
    rw [state]
    decide
  have step : Steps im s 21 21 (resumed s) := symRun_sound resume boot_at s pc ok
  have counter : (resumed s).getReg .x25 = BitVec.ofNat 64 0 := by
    change s.getMem (s.getReg .x2) = _
    rw [state, ix] <;> rfl
  exact step.trans (restore_steps' rfl (Nat.zero_le _) counter rfl)

structure BootFrame (z : MachineState) (h : Hash) (inv : Invariant) (s : MachineState) : Prop where
  pc : s.pc = 0x11cc
  state : s.getReg .x2 = 0x18d0
  counter : s.getMem 0x18d0 = 0
  paid : s.getMem 0x18d8 = 0
  log : s.getMem Alias29.U2752.SignerLog.Log.LOG = 0
  message : ∀ p ∈ [48,56,64,72], s.getMem p = z.getMem p
  lo : s.getMem 0x18e0 = (h (SaltWire.seed z)).extractLsb' 0 64
  hi : s.getMem 0x18e8 = ((h (SaltWire.seed z)).extractLsb' 64 64 <<< (36 : Nat)) >>> (36 : Nat)
  table : Alias29.Images.Hot.Table s
  tables : ∀ m, (∀ p : {p : Word // Outside p}, p.val.toNat < 4096 ∨ 4160 ≤ p.val.toNat →
    m p = s.getMem p.val) → inv [] m

theorem BootFrame.live (w : BootFrame z h inv s) {pair : Node × Node}
    (tokens : Signer.TopTokens.Stored s pair) :
    Live' z h (Signer.TopTokens.mark pair) inv (2^25) 26 initialTape (firstScan s) := by
  have d : ResumeData z h (Signer.TopTokens.mark pair) inv (2^25) 26 initialTape s :=
    ⟨rfl, fun j hj => by simp at hj, w.message, w.lo, w.hi, w.table, tokens.tokens, w.tables⟩
  refine ⟨d.live (t := s) w.state (fun _ => rfl) ?_ ?_ ⟨by decide, le_rfl⟩ (by decide), ?_⟩
  · rw [w.paid] <;> rfl
  · exact w.counter
  · apply logInv_nil
    exact (resumed_mem s 0 Alias29.U2752.SignerLog.Log.LOG (by right; decide)).trans w.log

def bootRun (sk : SecretKey) (m : Message) (h : Hash) :=
  evalWithAnswerFn h (selfRunUntil im (fun s => s.pc = 0x11cc) CYCLE_LIMIT (tailEntry sk m))

theorem boot_link {sk : SecretKey} {m : Message} {b : ℕ}
    (gate : evalWithAnswerFn h (markedLost sk μ) = false)
    (front : BootFrame (tailEntry sk m) h inv (bootRun sk m h).1)
    (tokens : ∀ pair, evalWithAnswerFn h (root scanFull sk) = some pair →
      Signer.TopTokens.Stored (bootRun sk m h).1 pair)
    (budget : (bootRun sk m h).2.steps + 28 ≤ b) :
    ∃ v, ExitLink im h (tailEntry sk m) v b ∧
      Live' (tailEntry sk m) h μ inv (2^25) 26 initialTape v := by
  obtain ⟨pair, hit, eq⟩ := marked_pair sk μ h gate
  have first : ExitLink im h (tailEntry sk m) (bootRun sk m h).1 (bootRun sk m h).2.steps :=
    stopped_link im h (fun s => s.pc = 0x11cc) CYCLE_LIMIT (tailEntry sk m)
  have final := boot_steps front.pc front.state front.counter
  refine ⟨_, (first.trans (ExitLink.steps final)).weaken budget, ?_⟩
  rw [← eq]
  exact front.live (tokens pair hit)

end
end Alias29.U2752.SignerLog.Scan.TargetStages

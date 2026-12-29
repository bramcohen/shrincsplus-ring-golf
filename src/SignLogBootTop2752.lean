import SignLogBootSelected2752

/-! See docs/reduction/SignLogBootTop2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan (Chosen)
open Alias29.U2752.SignerLog.Log (LOG)
open Alias29.U2752.KeygenPath (selfRunUntil)
open Alias29.U2752.Top (root scanFull)
open Alias29.Images.FieldTree (Node)
open Uniform2752.Asked (calls)
open Uniform2752.Digest (Mark)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

private theorem enter_at :
    CodeAt image 0x1000 (Signer.Entry.callCode ++ [0x00051463, 0x3580006f]) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem enter_top (sk : SecretKey) (m : Message) :
    let z := tailEntry sk m
    Steps image z 4 4 (Signer.Entry.treeState z) ∧
      Signer.Entry.Invocation sk m z (Signer.Entry.treeState z) := by
  have init := Signer.Entry.initial sk m
  rw [show tailEntry sk m = initialState images2752 .sign (sk,m) from initial_sign_eq (sk,m)]
  have code : CodeAt image 0x1000 Signer.Entry.callCode :=
    CodeAt.sub enter_at 0 4 (by decide)
  exact ⟨symRun_sound Signer.Entry.setup code _ init.pc True.intro, Signer.Entry.arguments init⟩

theorem leave_top {t : MachineState} (pc : t.pc = 0x1010) (hit : t.getReg .x10 ≠ 0) :
    Steps image t 1 1 (t.setPC 0x1018) := by
  have op : fetch image t = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch_at enter_at 4 _ rfl t pc).trans rfl
  have step : ordinaryStep t (.base (.BNE .x10 .x0 8)) = some (t.setPC 0x1018) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true,
      bne_iff_ne, show t.getReg .x0 = 0 from rfl, pc, if_pos hit] <;> rfl
  exact .step op step (.refl _)

def topRun (sk : SecretKey) (m : Message) (h : Hash) :=
  evalWithAnswerFn h (selfRunUntil image (fun s => s.pc = 0x1010) CYCLE_LIMIT
    (Signer.Entry.treeState (tailEntry sk m)))

structure TopReturn (sk : SecretKey) (m : Message) (h : Hash) (mark : Mark) (a : ℕ) : Prop where
  pc : (topRun sk m h).1.pc = 0x1010
  hit : (topRun sk m h).1.getReg .x10 ≠ 0
  chosen : Chosen (tailEntry sk m) mark (topRun sk m h).1
  log : (topRun sk m h).1.getMem LOG = (tailEntry sk m).getMem LOG
  budget : (topRun sk m h).2.steps + 55512 ≤ a

theorem top_link {sk : SecretKey} {m : Message} {h : Hash} {mark : Mark} {a : ℕ}
    (topHit : TopReturn sk m h mark a) :
    ExitLink image h (tailEntry sk m) ((topRun sk m h).1.setPC 0x1018)
      (4 + (topRun sk m h).2.steps + 1) := by
  have tree : ExitLink image h (Signer.Entry.treeState (tailEntry sk m))
      (topRun sk m h).1 (topRun sk m h).2.steps :=
    stopped_link image h (fun s => s.pc = 0x1010) CYCLE_LIMIT _
  exact ((ExitLink.steps (enter_top sk m).1).trans tree).trans
    (ExitLink.steps (leave_top topHit.pc topHit.hit))

theorem actual_of_top {sk : SecretKey} {m : Message} {a b : ℕ}
    (room : Room a b)
    (work : ∀ (h : Hash) (p : Node × Node), evalWithAnswerFn h (root scanFull sk) = some p →
      TopReturn sk m h (Signer.TopTokens.mark p) a ∧
      (∀ q ∈ calls h (startup sk m), common q) ∧
      LowerPaths (tailEntry sk m) h (Signer.TopTokens.mark p)
        (scanMemory (tailEntry sk m) h (topRun sk m h).1)
        (evalWithAnswerFn h (startup sk m)) b) :
    ActualCover sk m := by
  intro h p pair miss
  obtain ⟨hit,clean,lower⟩ := work h p pair
  have start : Started sk m h (evalWithAnswerFn h (startup sk m)) := ⟨clean,rfl⟩
  have budget := hit.budget
  exact selected_gaveUp start (top_link hit) hit.chosen hit.log
    (by omega : 4 + (topRun sk m h).2.steps + 1 + 55507 ≤ a) lower room miss

end
end Alias29.U2752.SignerLog.Scan.TargetStages

import LeafRetainedReveal
import SignLogOwnerOutcome2752
import SignLogCapTables2752
import SignLogA5Permit2752
import SignLogCanonCalls2752

/-! Count and trace preservation to the owner log handler.
See SignLogA5OwnerCuts2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.OwnerPath (Height resume)
open Alias29.U2752.LogCap (HasCounts)
open Uniform2754.Calls.Digest (Stage)
open Refusal (Row returned)
open Issue (Prefix TracePrefix ownerStop)
open Issue.Opening
open Alias29.U2752.Retained (Kept)
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

def countFrame (s t : MachineState) : Prop :=
  ∀ x : Word, CountCell x → t.getMem x = s.getMem x

theorem countTrans : ∀ s t u, countFrame s t → countFrame t u → countFrame s u :=
  fun _ _ _ f g x hx => (g x hx).trans (f x hx)

theorem counts : ∀ s t, HasCounts s → countFrame s t → HasCounts t :=
  fun _ _ ok frame => allCounts.preserve ok frame

def Dry (h : Hash) (s t : MachineState) (n : ℕ) :=
  Prefix image h ownerStop s t n ∧ TracePrefix h ownerStop s t n []

section
variable {h : Hash} {s t u : MachineState} {n m c : ℕ}

theorem Dry.refl : Dry h s s 0 := ⟨Prefix.refl,TracePrefix.refl⟩

theorem Dry.trans (a : Dry h s t n) (b : Dry h t u m) : Dry h s u (n+m) :=
  ⟨a.1.trans b.1,a.2.trans b.2⟩

theorem Dry.ordinary {i : Instruction} (go : ¬ ownerStop s)
    (op : fetch image s = some i) (step : ordinaryStep s i = some t) :
    Dry h s t 1 := ⟨Prefix.ordinary go op step,TracePrefix.ordinary go op step⟩

private theorem emptyCalls (run : Steps image s n c t) :
    Canon.L image ownerStop h s n = [] := by
  induction run with
  | refl => rfl
  | @step s u t i k d op step tail ih =>
    by_cases cut : ownerStop s
    · exact Canon.stuck_calls (.inl cut) _
    · exact (Canon.ordinary_step (h := h) cut op step k).1.trans ih

theorem drySteps (p : Prefix image h ownerStop s t n) (run : Steps image s n c t) :
    Dry h s t n := by
  refine ⟨p,?_⟩
  have eq := congrArg Prod.fst (p 0)
  rw [Nat.zero_add] at eq
  change Canon.E image ownerStop h s n = t at eq
  intro k
  have out := (Canon.calls_split (im := image) (cut := ownerStop) (h := h) n s k).1
  rw [eq,Nat.add_comm n k,emptyCalls run] at out
  exact out
end

theorem dryTest (code : Branches image) (l : Height) (s : MachineState) (h : Hash)
    (pc : s.pc = resume l) {w : Word} (ok : s.getReg .x10 = w) (hw : w = 0 ∨ w = 1) :
    Dry h s (if w = 0 then (s.setReg .x6 4).setPC (resume l + 16) else dispatched l s) 3 := by
  have a := code.test l
  have b := code.hit l
  let u := (s.setReg .x6 4).setPC (resume l + 4)
  let v := (s.setReg .x6 4).setPC (resume l + 12)
  have load : fetch image s = some (.base (.ADDI .x6 .x0 4)) := (CodeAt.fetch a s pc).trans rfl
  have one : ordinaryStep s (.base (.ADDI .x6 .x0 4)) = some u := by
    change some ((s.setReg .x6 4).setPC (s.pc+4)) = _; rw [pc]
  have test : fetch image u = some (.base (.BNE .x10 .x6 8)) :=
    (CodeAt.fetch_at a 1 _ rfl u rfl).trans rfl
  have two : ordinaryStep u (.base (.BNE .x10 .x6 8)) = some v := by
    rw [classify_sound (m := .branch .ne .x10 .x6 8) rfl, Micro.exec,
      show u.getReg .x10 = w from ok,show u.getReg .x6 = 4 from rfl]
    rcases hw with rfl | rfl <;> cases l <;> rfl
  have test' : fetch image v = some (.base (.BNE .x10 .x0 8)) := (CodeAt.fetch b v rfl).trans rfl
  have three : ordinaryStep v (.base (.BNE .x10 .x0 8)) =
      some (if w = 0 then (s.setReg .x6 4).setPC (resume l + 16) else dispatched l s) := by
    rw [classify_sound (m := .branch .ne .x10 .x0 8) rfl, Micro.exec,
      show v.getReg .x10 = w from ok,show v.getReg .x0 = 0 from rfl]
    rcases hw with rfl | rfl <;> cases l <;> rfl
  have g : ¬ ownerStop s := by unfold ownerStop; rw [pc]; cases l <;> decide
  have gu : ¬ ownerStop u := by
    unfold ownerStop; rw [show u.pc = resume l + 4 from rfl]; cases l <;> decide
  have gv : ¬ ownerStop v := by
    unfold ownerStop; rw [show v.pc = resume l + 12 from rfl]; cases l <;> decide
  exact ((Dry.ordinary g load one).trans (Dry.ordinary gu test two)).trans
    (Dry.ordinary gv test' three)

private theorem dryMiss (branches : MissBranches image) (code : Branches image) (l : Height) (s : MachineState) (h : Hash)
    (pc : s.pc = resume l) (ok : s.getReg .x10 = 0) :
    Dry h s (missed s) 4 := by
  have pre := dryTest code l s h pc ok (.inl rfl)
  rw [if_pos rfl] at pre
  let y := (s.setReg .x6 4).setPC (resume l + 16)
  have gy : ¬ ownerStop y := by
    unfold ownerStop; rw [show y.pc = resume l + 16 from rfl]; cases l <;> decide
  obtain ⟨off,op,target⟩ := branches l
  have jump : ordinaryStep y (.base (.JAL .x0 off)) = some (missed s) := by
    change some ((s.setReg .x6 4).setPC (resume l + 16 + signExtend21 off)) = _
    rw [target]; rfl
  exact pre.trans (Dry.ordinary gy (op y rfl) jump)

private theorem ownerHeight (r : Row) (owner : failedStage r = .owner) :
    ∃ l : Height, r.caller = resume l := by
  cases r with
  | owner4 => exact ⟨.h4,rfl⟩
  | owner5 => exact ⟨.h5,rfl⟩
  | owner6 => exact ⟨.h6,rfl⟩
  | ht0 | ht1 | ht2 => contradiction

private theorem cutAt {s : MachineState} {f : Stage} {k : ℕ}
    (h : Hash) (cut : RetryCut s f k) (owner : f = .owner) :
    ∃ t, Dry h s t (k-45) ∧ t.pc = 0x8ce8 ∧ t.getReg .x2 = s.getReg .x2 ∧
      LowerFrame s t ∧ countFrame s t ∧ Kept s t := by
  cases cut with
  | handler _ pc =>
    rw [owner] at pc
    exact ⟨s,Dry.refl,pc,rfl,⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun _ _ => rfl,fun _ _ => rfl⟩
  | zero r pc zero =>
    obtain ⟨l,same⟩ := ownerHeight r owner
    exact ⟨missed s,dryMiss miss_code branch_code l s h (pc.trans same) zero,
      rfl,rfl,⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun _ _ => rfl,fun _ _ => rfl⟩
  | refused r pc four base link =>
    obtain ⟨l,same⟩ := ownerHeight r owner
    have beginPath := drySteps (refusal_return (h := h) r pc four base link)
      (r.returns pc four base link)
    have last := dryMiss miss_code branch_code l (returned r s) h same rfl
    exact ⟨_,beginPath.trans last,rfl,rfl,⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun _ _ => rfl,fun _ _ => rfl⟩

#print axioms cutAt

theorem ownerCutKept (h : Hash) (s : MachineState) (k : ℕ) (cut : RetryCut s .owner k) :
    ∃ t, Prefix image h ownerStop s t (k-45) ∧
      TracePrefix h ownerStop s t (k-45) [] ∧
      t.pc = 0x8ce8 ∧ t.getReg .x2 = s.getReg .x2 ∧
      LowerFrame s t ∧ countFrame s t ∧ Kept s t := by
  obtain ⟨t,run,out⟩ := cutAt h cut rfl
  exact ⟨t,run.1,run.2,out⟩

#print axioms countTrans
#print axioms counts
#print axioms Dry.refl
#print axioms Dry.trans
#print axioms Dry.ordinary
#print axioms drySteps
theorem ownerCut (h : Hash) (s : MachineState) (k : ℕ) (cut : RetryCut s .owner k) :
    ∃ t, Prefix image h ownerStop s t (k-45) ∧
      TracePrefix h ownerStop s t (k-45) [] ∧
      t.pc = 0x8ce8 ∧ t.getReg .x2 = s.getReg .x2 ∧
      LowerFrame s t ∧ countFrame s t := by
  obtain ⟨t,pre,tr,pc,base,fr,cf,_⟩ := ownerCutKept h s k cut
  exact ⟨t,pre,tr,pc,base,fr,cf⟩

#print axioms ownerCutKept
#print axioms ownerCut
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

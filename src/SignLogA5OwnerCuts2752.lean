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
set_option autoImplicit false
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

section
variable {s t : MachineState} {n : ℕ}
/- ReaderPhysicalUnique2752.md. No positive prefix of the packing suffix
can reach another successful owner return. -/
structure FinalDry (h : Hash) (s t : MachineState) (n : ℕ) : Prop where
  run : Dry h s t n
  away : ∀ k, 0 < k → k ≤ n → ∀ l, (Issue.observe image h ownerStop k s).1.pc ≠ resume l

theorem FinalDry.refl (h : Hash) (s : MachineState) : FinalDry h s s 0 :=
  ⟨Dry.refl,fun _ a b => False.elim (by omega)⟩

theorem FinalDry.step {h : Hash} (d : Dry h s t 1)
    (avoid : ∀ l, t.pc ≠ OwnerPath.resume l) : FinalDry h s t 1 := by
  refine ⟨d,?_⟩
  intro k pos le
  have eq : (Issue.observe image h ownerStop k s).1 = t := by
    rw [show k = 0+1 by omega,d.1 0]
    rfl
  rw [eq]
  exact avoid

theorem FinalDry.trans {h : Hash} {u : MachineState} {m : ℕ}
    (a : FinalDry h s t n) (b : FinalDry h t u m) : FinalDry h s u (n+m) := by
  refine ⟨a.run.trans b.run,?_⟩
  intro k pos le
  by_cases low : k ≤ n
  · exact a.away k pos low
  · rw [show k = k-n+n by omega,a.run.1 (k-n)]
    exact b.away _ (by omega) (by omega)

end

theorem dryMiss (branches : MissBranches image) (code : Branches image) (l : Height) (s : MachineState) (h : Hash)
    (pc : s.pc = resume l) (ok : s.getReg .x10 = 0) :
    FinalDry h s (missed s) 4 := by
  have a := code.test l
  have b := code.hit l
  let u := (s.setReg .x6 4).setPC (resume l + 4)
  let v := (s.setReg .x6 4).setPC (resume l + 12)
  have load : fetch image s = some (.base (.ADDI .x6 .x0 4)) :=
    (CodeAt.fetch a s pc).trans rfl
  have one : ordinaryStep s (.base (.ADDI .x6 .x0 4)) = some u := by
    change some ((s.setReg .x6 4).setPC (s.pc+4)) = _
    rw [pc]
  have test : fetch image u = some (.base (.BNE .x10 .x6 8)) :=
    (CodeAt.fetch_at a 1 _ rfl u rfl).trans rfl
  have two : ordinaryStep u (.base (.BNE .x10 .x6 8)) = some v := by
    rw [classify_sound (m := .branch .ne .x10 .x6 8) rfl, Micro.exec,
      show u.getReg .x10 = 0 from ok,show u.getReg .x6 = 4 from rfl]
    cases l <;> rfl
  have test' : fetch image v = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch b v rfl).trans rfl
  let y := v.setPC (resume l + 16)
  have three : ordinaryStep v (.base (.BNE .x10 .x0 8)) = some y := by
    rw [classify_sound (m := .branch .ne .x10 .x0 8) rfl, Micro.exec,
      show v.getReg .x10 = 0 from ok,show v.getReg .x0 = 0 from rfl]
    cases l <;> rfl
  have g : ¬ ownerStop s := by unfold ownerStop; rw [pc]; cases l <;> decide
  have gu : ¬ ownerStop u := by
    unfold ownerStop
    rw [show u.pc = resume l + 4 from rfl]
    cases l <;> decide
  have gv : ¬ ownerStop v := by
    unfold ownerStop
    rw [show v.pc = resume l + 12 from rfl]
    cases l <;> decide

  have gy : ¬ ownerStop y := by
    unfold ownerStop
    rw [show y.pc = resume l + 16 from rfl]
    cases l <;> decide
  obtain ⟨off,op,target⟩ := branches l
  have jump : ordinaryStep y (.base (.JAL .x0 off)) = some (missed s) := by
    change some ((s.setReg .x6 4).setPC (resume l + 16 + signExtend21 off)) = _
    rw [target]
    rfl
  have fa := FinalDry.step (h := h) (Dry.ordinary g load one) (by
    intro r
    rw [show u.pc = resume l + 4 from rfl]
    cases l <;> cases r <;> decide)
  have fb := FinalDry.step (h := h) (Dry.ordinary gu test two) (by
    intro r
    rw [show v.pc = resume l + 12 from rfl]
    cases l <;> cases r <;> decide)
  have fc := FinalDry.step (h := h) (Dry.ordinary gv test' three) (by
    intro r
    rw [show y.pc = resume l + 16 from rfl]
    cases l <;> cases r <;> decide)
  have fd := FinalDry.step (h := h) (Dry.ordinary gy (op y rfl) jump) (by
    intro r
    rw [show (missed s).pc = 0x8ce8 from rfl]
    cases l <;> cases r <;> decide)
  exact ((fa.trans fb).trans fc).trans fd

#print axioms FinalDry.refl
#print axioms FinalDry.step
#print axioms FinalDry.trans
#print axioms dryMiss

theorem ownerHeight (r : Row) (owner : failedStage r = .owner) :
    ∃ l : Height, r.caller = resume l := by
  cases r with
  | owner4 => exact ⟨.h4,rfl⟩
  | owner5 => exact ⟨.h5,rfl⟩
  | owner6 => exact ⟨.h6,rfl⟩
  | ht0 | ht1 | ht2 => contradiction

#print axioms ownerHeight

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
    exact ⟨missed s,(dryMiss miss_code branch_code l s h (pc.trans same) zero).run,
      rfl,rfl,⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun _ _ => rfl,fun _ _ => rfl⟩
  | refused r pc four base link =>
    obtain ⟨l,same⟩ := ownerHeight r owner
    have beginPath := drySteps (refusal_return (h := h) r pc four base link)
      (r.returns pc four base link)
    have last := dryMiss miss_code branch_code l (returned r s) h same rfl
    exact ⟨_,beginPath.trans last.run,rfl,rfl,⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun _ _ => rfl,fun _ _ => rfl⟩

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

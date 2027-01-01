import SignLogSeedSpan2752

/-! See docs/reduction/SignLogBootSpan2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.U2752.SignerLog.Log (LOG)
open Alias29.Contest.SaltWire (seed)
open Alias29.U2752.KeygenPath (selfRunUntil)
open Uniform2752.Asked (calls)
open Uniform2752.Digest (Mark)
open Issue (Prefix TracePrefix)
open BootRange (either)
open PathWindow (Quiet slice slice_at slice_run)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {sk : SecretKey} {m : Message} {h : Hash} {mark : Mark}
    {tree : MachineState} {a : ℕ}

structure TopTravel (sk : SecretKey) (m : Message) (h : Hash) (mark : Mark) (a : ℕ) : Prop
    extends TopReturn sk m h mark a where
  span : BootSpan (tailEntry sk m) (topRun sk m h).1
  seedWords : SeedWords (tailEntry sk m) (topRun sk m h).1
  before : Prefix image h either (Signer.Entry.treeState (tailEntry sk m))
    (topRun sk m h).1 (topRun sk m h).2.steps
  queries : ∃ qs, TracePrefix h either (Signer.Entry.treeState (tailEntry sk m))
    (topRun sk m h).1 (topRun sk m h).2.steps qs ∧ ∀ q ∈ qs, common q

theorem enter_quiet (sk : SecretKey) (m : Message) :
    Quiet image either (tailEntry sk m) (Signer.Entry.treeState (tailEntry sk m)) 4 := by
  have pc : (tailEntry sk m).pc = 0x1000 := by
    rw [show tailEntry sk m = initialState images2752 .sign (sk,m) from initial_sign_eq (sk,m)]
    exact (Signer.Entry.initial sk m).pc
  have localCode : CodeAt (slice 0x1000 Signer.Entry.callCode) 0x1000 Signer.Entry.callCode :=
    slice_at (by decide) (by decide) (by decide)
  have run := symRun_sound Signer.Entry.setup localCode (tailEntry sk m) pc True.intro
  have placed : CodeAt image 0x1000 Signer.Entry.callCode :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have clear : ∀ u : MachineState, (0x1000 : Word).toNat ≤ u.pc.toNat →
      u.pc.toNat < (0x1000 : Word).toNat + 4 * Signer.Entry.callCode.length → ¬ either u := by
    intro u lo hi
    have band := And.intro lo hi
    unfold either bootStop scanStop
    rintro (e|e) <;> rw [e] at band <;> exact absurd band (by decide)
  exact (slice_run placed clear run).2

theorem leave_quiet (pc : tree.pc = 0x1010) (hit : tree.getReg .x10 ≠ 0) :
    Quiet image either tree (tree.setPC 0x1018) 1 := by
  have go : ¬ either tree := by unfold either bootStop scanStop; rw [pc]; decide
  have one {u : MachineState} {c : ℕ} (run : Steps image tree 1 c u) :
      Quiet image either tree u 1 := by
    cases run with
    | step op step rest =>
      cases rest
      exact .step go op step .refl
  exact one (leave_top pc hit)

theorem selected_span (d : Chosen (tailEntry sk m) mark tree)
    (log : tree.getMem LOG = (tailEntry sk m).getMem LOG)
    (span : BootSpan (tailEntry sk m) tree) (words : SeedWords (tailEntry sk m) tree) :
    ∃ s j, j ≤ 51860 ∧ Quiet image either (tree.setPC 0x1018) s j ∧
      Counted (tailEntry sk m) mark s ∧ s.getMem LOG = 0 ∧
      SavedPath.Data tree s ∧ BootSpan (tailEntry sk m) s ∧
      SeedWords (tailEntry sk m) s := by
  have same : tailEntry sk m = initialState images2752 .sign (sk,m) := initial_sign_eq _
  have zero := log.trans (log_empty sk m)
  rw [same] at d span words ⊢
  obtain ⟨s,j,cost,hj,_,run,_,saved,counted,frame⟩ := selected_counts_both d
  have here : BootRange.Inside (tree.setPC 0x1018) := BootRange.start (by
    change BootRange.body 0x1018 = true
    decide)
  refine ⟨s,j,hj,BootRange.ordinary here run,counted,(frame LOG (by decide)).trans zero,
    ⟨saved,(PathData.loaded (sk,m)).transfer fun x lo _ =>
      counted.frame x (.inr (.inr (by omega)))⟩,?_,?_⟩
  · intro x lo hi
    exact (frame x (.inr (by omega))).trans (span x lo hi)
  · intro x hx
    exact (frame x (.inl (by rcases hx with rfl|rfl <;> decide))).trans (words x hx)

theorem TopTravel.front_full (top : TopTravel sk m h mark a) (room : a ≤ CYCLE_LIMIT) :
    bootStop (evalWithAnswerFn h (bothRun sk m)).1 ∧
    BootSpan (tailEntry sk m) (evalWithAnswerFn h (startup sk m)) ∧
    Front sk m h mark (scanMemoryPlus (tailEntry sk m) h (topRun sk m h).1)
      (evalWithAnswerFn h (startup sk m)) a := by
  obtain ⟨s,j,cap,travel,d,zero,saved,span,words⟩ := selected_span top.chosen top.log top.span top.seedWords
  have initial : BeforeSeed (tailEntry sk m) (tailEntry sk m) := by
    rw [show tailEntry sk m = initialState images2752 .sign (sk,m) from initial_sign_eq (sk,m)]
    exact BeforeSeed.initial (sk,m)
  obtain ⟨u,r,c,first,kept,live⟩ := counted_span d initial zero saved span words h
  obtain ⟨qs,trace,ok⟩ := top.queries
  obtain ⟨p0,q0⟩ := (enter_quiet sk m).sound h
  obtain ⟨p1,q1⟩ := (leave_quiet top.pc top.hit).sound h
  obtain ⟨p2,q2⟩ := travel.sound h
  have pre := (((p0.trans top.before).trans p1).trans p2).trans r
  have callsRun := (((q0.trans trace).trans q1).trans q2).trans c
  let total := 4 + (topRun sk m h).2.steps + 1 + j + 3619
  have enough : total + 28 ≤ a := by have := top.budget; unfold total; omega
  have small : total ≤ CYCLE_LIMIT := by omega
  have done : either u := .inl first.pc
  have reached := pre.finish (.inl done) small
  have state : (evalWithAnswerFn h (bothRun sk m)).1 = u := congrArg Prod.fst reached
  have ticks : (evalWithAnswerFn h (bothRun sk m)).2.steps = total := congrArg Prod.snd reached
  have order : bootStop (evalWithAnswerFn h (bothRun sk m)).1 := by rw [state]; exact first.pc
  obtain ⟨eq,cost⟩ := boot_before_scan order (by omega)
  have pivot : (bootRun sk m h).1 = u := eq.trans state
  obtain ⟨start,fee,queries⟩ := startup_first order (by omega)
    (by rw [pivot]; exact first.state) (by rw [pivot]; exact first.index)
  rw [pivot] at start
  have clean : ∀ q ∈ calls h (startup sk m), common q := by
    have list : calls h (bothRun sk m) = qs ++ [seed (tailEntry sk m)] := by
      simpa only [List.nil_append,List.append_nil] using callsRun.finish (.refl _) done small
    rw [queries,list]
    intro q hq
    rcases List.mem_append.mp hq with left | right
    · exact ok q left
    · rw [List.mem_singleton.mp right]
      exact common_seed _
  refine ⟨order,by rw [start]; exact kept,⟨clean,rfl⟩,by omega,records_withMemory _ _ _,?_⟩
  rw [start]
  exact live

theorem TopTravel.front (top : TopTravel sk m h mark a) (room : a ≤ CYCLE_LIMIT) :
    bootStop (evalWithAnswerFn h (bothRun sk m)).1 ∧
    PathWire.Span (tailEntry sk m) (evalWithAnswerFn h (startup sk m)) ∧
    Front sk m h mark (scanMemoryPlus (tailEntry sk m) h (topRun sk m h).1)
      (evalWithAnswerFn h (startup sk m)) a := by
  obtain ⟨stop,span,ready⟩ := top.front_full room
  exact ⟨stop,span.path,ready⟩

end
end Alias29.U2752.SignerLog.Scan.TargetStages

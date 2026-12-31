import SignLogIndexedBootFrame2752

/-! See docs/reduction/SignLogIndexedBootProof2752.md. -/
namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest.SaltWire (seed)
open Alias29.Images.FieldTree (Node)
open Signer.Scan
open Signer.TopTokens (mark)
open SignerLog (image sub)
open SignerLog.Log (LOG)
open SignerLog.Scan.CapBootRange (either)
open SignerLog.Scan.PathWindow (Quiet slice slice_at slice_run)
open SignerLog.Scan.TargetStages (common)
open SignerLog.Scan.TargetStages.CapSeed (common_seed)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open Uniform2752.Asked (calls)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {sk : SecretKey} {m : Message} {h : Hash} {p : Node × Node} {tree : MachineState}

private theorem enter_at :
    CodeAt image 0x1000 (Signer.Entry.callCode ++ [0x00051463, 0x3580006f]) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem leave_top {t : MachineState} (pc : t.pc = 0x1010) (hit : t.getReg .x10 ≠ 0) :
    Steps image t 1 1 (t.setPC 0x1018) := by
  have op : fetch image t = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch_at enter_at 4 _ rfl t pc).trans rfl
  have step : ordinaryStep t (.base (.BNE .x10 .x0 8)) = some (t.setPC 0x1018) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true,
      bne_iff_ne, show t.getReg .x0 = 0 from rfl, pc, if_pos hit] <;> rfl
  exact .step op step (.refl _)

theorem enter_quiet (sk : SecretKey) (m : Message) :
    Quiet image either (tailEntry sk m) (Signer.Entry.treeState (tailEntry sk m)) 4 := by
  have pc : (tailEntry sk m).pc = 0x1000 := by
    exact initialState_pc _ _ _
  have localCode : CodeAt (slice 0x1000 Signer.Entry.callCode) 0x1000 Signer.Entry.callCode :=
    slice_at (by decide) (by decide) (by decide)
  have run := symRun_sound Signer.Entry.setup localCode (tailEntry sk m) pc True.intro
  have placed : CodeAt image 0x1000 Signer.Entry.callCode :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have clear : ∀ u : MachineState, (0x1000 : Word).toNat ≤ u.pc.toNat →
      u.pc.toNat < (0x1000 : Word).toNat + 4 * Signer.Entry.callCode.length → ¬ either u := by
    intro u lo hi
    have band := And.intro lo hi
    unfold either
    rintro (e|e) <;> rw [e] at band <;> exact absurd band (by decide)
  exact (slice_run placed clear run).2

theorem leave_quiet (pc : tree.pc = 0x1010) (hit : tree.getReg .x10 ≠ 0) :
    Quiet image either tree (tree.setPC 0x1018) 1 := by
  have go : ¬ either tree := by unfold either; rw [pc]; decide
  have one {u : MachineState} {c : ℕ} (run : Steps image tree 1 c u) :
      Quiet image either tree u 1 := by
    cases run with
    | step op step rest =>
      cases rest
      exact .step go op step .refl
  exact one (leave_top pc hit)

structure Returned (sk : SecretKey) (m : Message) (h : Hash) (p : Node × Node)
    (tree : MachineState) : Prop where
  pc : tree.pc = 0x1010
  hit : tree.getReg .x10 ≠ 0
  chosen : Chosen (tailEntry sk m) (mark p) tree
  pair : chosenPair tree = p
  log : tree.getMem LOG = 0
  words : ∀ x : Word, x = 16 ∨ x = 24 → tree.getMem x = (tailEntry sk m).getMem x
  span : BootSpan (tailEntry sk m) tree
  trace : ∃ n qs, n ≤ 4416094483 ∧
    Prefix image h either (Signer.Entry.treeState (tailEntry sk m)) tree n ∧
    TracePrefix h either (Signer.Entry.treeState (tailEntry sk m)) tree n qs ∧ ∀ q ∈ qs, common q

theorem Returned.boot (d : Returned sk m h p tree) :
    BootFrame (tailEntry sk m) tree h p (evalWithAnswerFn h (bothRun sk m)).1 ∧
      (evalWithAnswerFn h (bothRun sk m)).2.steps + 33 ≤ 4416150000 ∧
      (∀ q ∈ calls h (bothRun sk m), common q) ∧
      BootSpan (tailEntry sk m) (evalWithAnswerFn h (bothRun sk m)).1 := by
  obtain ⟨n,qs,cap,top,trace,ok⟩ := d.trace
  obtain ⟨u,j,bound,post,queries,frame,span⟩ :=
    from_choice (input := (sk,m)) h d.chosen d.pair d.log d.words d.span
  obtain ⟨p0,q0⟩ := (enter_quiet sk m).sound h
  obtain ⟨p1,q1⟩ := (leave_quiet d.pc d.hit).sound h
  have step := ((p0.trans top).trans p1).trans post
  have logs := ((q0.trans trace).trans q1).trans queries
  let total := 4 + n + 1 + (j+3619)
  have budget : total + 33 ≤ 4416150000 := by unfold total; omega
  have small : total ≤ CYCLE_LIMIT := by
    have : 4416150000 ≤ CYCLE_LIMIT := by decide +kernel
    omega
  have done : either u := .inl frame.pc
  have reached := step.finish (.inl done) small
  have state : (evalWithAnswerFn h (bothRun sk m)).1 = u := congrArg Prod.fst reached
  have ticks : (evalWithAnswerFn h (bothRun sk m)).2.steps = total := congrArg Prod.snd reached
  have list : calls h (bothRun sk m) = qs ++ [seed (tailEntry sk m)] := by
    have finished := logs.finish (.refl _) done small
    simp only [List.nil_append,List.append_nil] at finished
    exact finished
  rw [state,ticks,list]
  refine ⟨frame,budget,?_,span⟩
  intro q hq
  rcases List.mem_append.mp hq with left | right
  · exact ok q left
  · rw [List.mem_singleton.mp right]
    exact common_seed _

#print axioms enter_quiet
#print axioms leave_quiet
#print axioms Returned.boot
end
end Alias29.U2752.LogCap.BootProof

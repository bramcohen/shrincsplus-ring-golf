import SignLogBootRootTransfer2752
import SignLogFloorBoot2752
namespace Alias29.U2752.LogCap.BootProof
section
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.HT3.Opening (Roots)
open SignerLog.Scan (logInv_nil)
open Signer.TopTokens (mark)
open SignerLog.Scan.TargetStages (startup)
open SignerLog.Scan.TargetStages.Retry.A5
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

def PhysicalResult (sk : SecretKey) (m : Message) (h : Hash) : Prop :=
  let u := (evalWithAnswerFn h (bothRun sk m)).1
  ((∃ t, SignerLog.CapIssue.Arrived (tailEntry sk m) h t ∧
    t.pc = 0x1010 ∧ t.getReg .x10 = 0) ∧ ¬ bootStop u) ∨
  ∃ t c, BootFrame (tailEntry sk m) t h (chosenPair t) u ∧
    BootSpan (tailEntry sk m) u ∧
    (evalWithAnswerFn h (bothRun sk m)).2.steps + 33 ≤ CYCLE_LIMIT ∧ Roots t c

theorem bootOfResult (out : ∀ sk m h, PhysicalResult sk m h) : SignFloor.BootGoal := by
  intro sk m h
  rcases out sk m h with ⟨miss,_⟩ | ⟨tree,c,d,span,limit,roots⟩
  · exact .inl miss
  obtain ⟨same,_⟩ := boot_before_scan d.pc (by omega)
  let p := chosenPair tree
  have frame : BootFrame (tailEntry sk m) tree h p (bootRun sk m h).1 := by
    rw [same]
    exact d
  have pads : PadZero (bootRun sk m h).1 := by rw [same]; exact span.pads
  obtain ⟨l,r⟩ := roots.smallPair
  have inv : Carry (tailEntry sk m) tree h (mark p) (bootRun sk m h).1 :=
    ⟨frame.saved,frame.table,frame.tokens.tokens,frame.path,frame.high,frame.seed,frame.counts,
      ⟨p,⟨rfl,frame.identity⟩,frame.tokens,Top.quotient_lt l,Top.quotient_lt r⟩,pads⟩
  have first := (boot_front d.pc limit frame.state frame.counter frame.paid
    ⟨frame.bitmap,logInv_nil frame.log⟩ inv).1
  rw [startup,evalWithAnswerFn_bind,evalWithAnswerFn_pure] at first
  exact .inr ⟨tree,mark p,trivial,first⟩

theorem rootsOfResult (out : ∀ sk m h, PhysicalResult sk m h) : returnedRootsGoal := by
  intro sk m h p tree ret
  obtain ⟨d,_,_,_⟩ := ret.boot
  rcases out sk m h with ⟨_,miss⟩ | ⟨t,c,frame,_,_,roots⟩
  · exact (miss d.pc).elim
  exact ⟨c,roots.sameSave frame.path d.path ret.chosen.bounds⟩

theorem launchOfResult (out : ∀ sk m h, PhysicalResult sk m h) : launchGoal :=
  launchFromBoot (boundsFromReturned (boundsFromReturnedRoots (rootsOfResult out)))
end
section
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan (Chosen chosenPair halt)
open Alias29.U2752.Signer.Scan.HT3.Opening (Roots)
open SignerLog (image)
open SignerLog.Scan.CapBootRange (either)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open SignerLog.Scan.TargetStages.Retry.A5 (returnedRootsGoal launchGoal)
open Signer.TopTokens (mark)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

def PhysicalTop : Prop :=
  ∀ (sk : SecretKey) (m : Message) (h : Hash), ∃ t n,
    n ≤ 4416094483 ∧
    Prefix image h either (Signer.Entry.treeState (tailEntry sk m)) t n ∧
    t.pc = 0x1010 ∧
    (t.getReg .x10 ≠ 0 →
      Chosen (tailEntry sk m) (mark (chosenPair t)) t ∧
      t.getMem SignerLog.Log.LOG = 0 ∧
      (∀ x : Word, x = 16 ∨ x = 24 → t.getMem x = (tailEntry sk m).getMem x) ∧
      BootSpan (tailEntry sk m) t ∧ ∃ c, Roots t c)

variable {sk : SecretKey} {m : Message} {h : Hash} {t : MachineState} {n : ℕ}

theorem miss_halt (pc : t.pc = 0x1010) (bad : t.getReg .x10 = 0) :
    ∃ u : MachineState, u.pc = 0x1374 ∧ Prefix image h either t u 4 ∧
      SignerLog.Scan.TargetStages.Issue.Endpoint image either u := by
  have code : CodeAt image 0x1010 [0x00051463,0x3580006f] :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have branch : fetch image t = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch_at code 0 _ rfl t pc).trans rfl
  have step : ordinaryStep t (.base (.BNE .x10 .x0 8)) = some (t.setPC 0x1014) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true,
      bne_iff_ne, show t.getReg .x0 = 0 from rfl, pc, if_neg (not_not.mpr bad)]
    rfl
  have jump : fetch image (t.setPC 0x1014) = some (.base (.JAL .x0 0x358)) :=
    (CodeAt.fetch_at code 1 _ rfl (t.setPC 0x1014) rfl).trans rfl
  let s := t.setPC 0x136c
  let u := execInstrBr s (.ADDI .x5 .x0 1)
  have first : fetch image s = some (.base (.ADDI .x5 .x0 1)) :=
    (CodeAt.fetch_at installed.exit 3 _ rfl s rfl).trans rfl
  have second : fetch image u = some (.base (.ADDI .x10 .x0 1)) :=
    (CodeAt.fetch_at installed.exit 4 _ rfl u rfl).trans rfl
  have last : fetch image (halt s) = some (.base .ECALL) :=
    (CodeAt.fetch_at installed.exit 5 _ rfl (halt s) rfl).trans rfl
  have p1 : Prefix image h either t (t.setPC 0x1014) 1 :=
    Prefix.ordinary (by unfold either; rw [pc]; decide) branch step
  have p2 : Prefix image h either t s 2 :=
    p1.trans (Prefix.ordinary (by change ¬ ((0x1014 : Word) = 0x11cc ∨ (0x1014 : Word) = 0x1238); decide) jump rfl)
  have p3 : Prefix image h either t u 3 :=
    p2.trans (Prefix.ordinary (by change ¬ ((0x136c : Word) = 0x11cc ∨ (0x136c : Word) = 0x1238); decide) first rfl)
  have p4 : Prefix image h either t (halt s) 4 :=
    p3.trans (Prefix.ordinary (by change ¬ ((0x1370 : Word) = 0x11cc ∨ (0x1370 : Word) = 0x1238); decide) second rfl)
  exact ⟨halt s, rfl, p4, .inr ⟨last, rfl⟩⟩

theorem missResult (pre : Prefix image h either (tailEntry sk m) t n)
    (room : n + 4 ≤ CYCLE_LIMIT) (pc : t.pc = 0x1010) (bad : t.getReg .x10 = 0) :
    PhysicalResult sk m h := by
  have atT := congrArg Prod.fst (pre 0)
  rw [Nat.zero_add] at atT
  change (evalWithAnswerFn h (KeygenPath.selfRunUntil image either n (tailEntry sk m))).1 = t at atT
  have past := SignerLog.CapIssue.stopped image h either n (tailEntry sk m)
  rw [atT] at past
  refine .inl ⟨⟨t,past,pc,bad⟩,?_⟩
  obtain ⟨u, hpc, trace, endpoint⟩ := miss_halt (h := h) pc bad
  have eq : (evalWithAnswerFn h (bothRun sk m)).1 = u :=
    congrArg Prod.fst ((pre.trans trace).finish endpoint room)
  rw [eq]
  change u.pc ≠ 0x11cc
  rw [hpc]
  decide

theorem resultOfPhysical (top : PhysicalTop) (sk : SecretKey) (m : Message) (h : Hash) :
    PhysicalResult sk m h := by
  obtain ⟨t,n,cap,path,pc,hit⟩ := top sk m h
  have pre := ((enter_quiet sk m).sound h).1.trans path
  have limit : 4416150000 ≤ CYCLE_LIMIT := by decide +kernel
  by_cases zero : t.getReg .x10 = 0
  · exact missResult pre (by omega) pc zero
  obtain ⟨chosen,log,words,span,c,roots⟩ := hit zero
  obtain ⟨u,j,bound,post,_,frame,kept⟩ :=
    from_choice (input := (sk,m)) h chosen rfl log words span
  have run := (pre.trans ((leave_quiet pc zero).sound h).1).trans post
  let total := 4 + n + 1 + (j+3619)
  have room : total + 33 ≤ CYCLE_LIMIT := by unfold total; omega
  have done : either u := .inl frame.pc
  have reached := run.finish (.inl done) (show total ≤ CYCLE_LIMIT by omega)
  have state : (evalWithAnswerFn h (bothRun sk m)).1 = u := congrArg Prod.fst reached
  have ticks : (evalWithAnswerFn h (bothRun sk m)).2.steps = total := congrArg Prod.snd reached
  refine .inr ⟨t,c,?_,?_,?_,roots⟩
  · rw [state]; exact frame
  · rw [state]; exact kept
  · rw [ticks]; exact room

theorem bootOfPhysical (top : PhysicalTop) : SignFloor.BootGoal :=
  bootOfResult (resultOfPhysical top)

theorem rootsOfPhysical (top : PhysicalTop) : returnedRootsGoal :=
  rootsOfResult (resultOfPhysical top)

theorem launchOfPhysical (top : PhysicalTop) : launchGoal :=
  launchOfResult (resultOfPhysical top)
end
end Alias29.U2752.LogCap.BootProof

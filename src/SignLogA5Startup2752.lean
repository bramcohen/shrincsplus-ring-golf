import SignLogA5AfterChoice2752

/-! Identify the physical endpoint at bothRun. See SignLogA5Startup2752.md. -/
namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog.HT3Walk (installedBatchInsertion)
open SignerLog.Scan.CapBootRange (either)
open SignerLog.Scan.TargetStages.Retry.A5 (StartupBanks)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open Alias29.U2752.Signer.Scan (halt)

variable {sk : SecretKey} {m : Message} {h : Hash} {t : MachineState} {n : ℕ}

theorem missExcludesBoot (pre : Prefix image h either (tailEntry sk m) t n)
    (room : n + 4 ≤ CYCLE_LIMIT) (pc : t.pc = 0x1010) (bad : t.getReg .x10 = 0) :
    ¬ bootStop (evalWithAnswerFn h (bothRun sk m)).1 := by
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
  have p1 := pre.trans (Prefix.ordinary (by unfold either; rw [pc]; decide) branch step)
  have p2 : Prefix image h either (tailEntry sk m) s (n+1+1) :=
    p1.trans (Prefix.ordinary (by change ¬ ((0x1014 : Word) = 0x11cc ∨ (0x1014 : Word) = 0x1238); decide) jump rfl)
  have p3 : Prefix image h either (tailEntry sk m) u (n+1+1+1) :=
    p2.trans (Prefix.ordinary (by change ¬ ((0x136c : Word) = 0x11cc ∨ (0x136c : Word) = 0x1238); decide) first rfl)
  have p4 : Prefix image h either (tailEntry sk m) (halt s) (n+4) :=
    p3.trans (Prefix.ordinary (by change ¬ ((0x1370 : Word) = 0x11cc ∨ (0x1370 : Word) = 0x1238); decide) second rfl)
  have eq : (evalWithAnswerFn h (bothRun sk m)).1 = halt s :=
    congrArg Prod.fst (p4.finish (.inr ⟨last,rfl⟩) room)
  rw [eq]
  change ¬ ((0x1374 : Word) = 0x11cc)
  decide

#print axioms missExcludesBoot

theorem jointHit : HitData := by
  apply hitOfRecords
  intro sk m h r t n first walk le pre flag
  exact ⟨walk.2.2.1.trans first.loaded.stack,
    Signer.Scan.HT3.Opening.roots_of_cells
      (hitCellsOfBatch installedBatchInsertion sk m h r t n first walk le pre flag)⟩

theorem keptChoice {μ : Uniform2752.Digest.Mark}
    (chosen : Signer.Scan.Chosen (tailEntry sk m) μ t)
    (cap : n ≤ 4416094483)
    (path : Prefix image h either (Signer.Entry.treeState (tailEntry sk m)) t n)
    (pc : t.pc = 0x1010) (hit : t.getReg .x10 ≠ 0) :
    Alias29.U2752.Retained.Kept t (evalWithAnswerFn h (bothRun sk m)).1 := by
  have pre := ((enter_quiet sk m).sound h).1.trans path
  have limit : 4416150000 ≤ CYCLE_LIMIT := by decide +kernel
  obtain ⟨u,j,bound,post,stop,kept⟩ := frameAfterChoice (input := (sk,m)) h chosen
  have run := (pre.trans ((leave_quiet pc hit).sound h).1).trans post
  have done : either u := .inl stop
  have reached := run.finish (.inl done) (show 4+n+1+(j+3619) ≤ CYCLE_LIMIT by omega)
  have state : (evalWithAnswerFn h (bothRun sk m)).1 = u := congrArg Prod.fst reached
  rw [state]
  exact kept.kept

theorem Returned.keptBoot {p : Alias29.Images.FieldTree.Node × Alias29.Images.FieldTree.Node}
    (ret : Returned sk m h p t) :
    Alias29.U2752.Retained.Kept t (evalWithAnswerFn h (bothRun sk m)).1 := by
  obtain ⟨n,_,cap,path,_⟩ := ret.trace
  exact keptChoice ret.chosen cap path ret.pc ret.hit

#print axioms keptChoice
#print axioms Returned.keptBoot

theorem banksAtBoot {sk : SecretKey} {m : Message} {h : Hash}
    (ok : bootStop (evalWithAnswerFn h (bothRun sk m)).1) :
    StartupBanks (evalWithAnswerFn h (bothRun sk m)).1 := by
  obtain ⟨r,t,n,first,walk,cap,path,banks⟩ := jointReturn sk m h
  have pre := ((enter_quiet sk m).sound h).1.trans path
  have limit : 4416150000 ≤ CYCLE_LIMIT := by decide +kernel
  by_cases zero : t.getReg .x10 = 0
  · exact (missExcludesBoot pre (by omega) walk.2.1 zero ok).elim
  have chosen := (jointHit sk m h r t n first walk cap path zero).1
  obtain ⟨u,j,bound,post,stop,kept⟩ :=
    banksAfterChoice (input := (sk,m)) h chosen banks
  have run := (pre.trans ((leave_quiet walk.2.1 zero).sound h).1).trans post
  let total := 4 + n + 1 + (j+3619)
  have done : either u := .inl stop
  have reached := run.finish (.inl done) (show total ≤ CYCLE_LIMIT by unfold total; omega)
  have state : (evalWithAnswerFn h (bothRun sk m)).1 = u := congrArg Prod.fst reached
  rw [state]
  exact kept

#print axioms jointHit
#print axioms banksAtBoot
end Alias29.U2752.LogCap.BootProof

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 22000

theorem startupBanksOfPaid (x : Paid) : StartupBanks x.v := by
  obtain ⟨frame,room,_⟩ := x.returned.boot
  have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  have eq := LogCap.startup_eq_first frame.pc limit frame.state frame.counter frame.paid
  rw [Paid.v,eq]
  apply (LogCap.BootProof.banksAtBoot frame.pc).move
  intro q lo _
  exact LogCap.first_mem _ q (by omega)

#print axioms startupBanksOfPaid
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

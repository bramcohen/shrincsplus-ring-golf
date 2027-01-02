import SignLogA5Joint2752
import SignLogA5DualTrace2752

namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Signer.Entry (treeState)
open SignerLog (image sub)
open SignerLog.Scan.CapBootRange (either)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open SignerLog.HT3Walk (WalkReturn walk_loaded_writes liveBlocks liveCall terminalLive)
open SignerLog.HT3Clear (TopStart firstCut withinFirstCut cutSite dualTrace boundedJoint CommonPrefix)
open SignerLog.Scan.TargetStages.Retry.A5 (BootZero StartupBanks)
theorem tracedSeekTop (sk : SecretKey) (m : Message) (h : Hash) :
    ∃ r i, FirstSeek sk m h r ∧ TopStart h (sk.extractLsb' 128 128) r ∧ StartupBanks r ∧ CommonPrefix h (treeState (tailEntry sk m)) r i := by
  have inputs : (readBuffer (initialState sub .sign (sk,m)) 0 32,
      readBuffer (initialState sub .sign (sk,m)) 48 32) = (sk,m) :=
    (loaded (kg := Keygen.Image2752.image) (sg := image) (vf := Verifier.image)
      .sign (sk,m) SignerLog.size_lt_limit).inputs
  have key : readBuffer (treeState (tailEntry sk m)) 0 32 = sk := (Prod.mk.inj inputs).1
  obtain ⟨r,i,j,stay,run,steps,cycles,a,mem,top,banks,trace⟩ :=
    boundedJoint (s := treeState (tailEntry sk m)) rfl rfl key h
  have base : dataBase (sub.image .sign) = 0xff6000 := SignerLog.base_eq
  have len : (sub.image .sign).data.length = 40960 := Signer.data_length
  have empty := BootZero.initial sub (sk,m) rfl rfl (by rw [base]; decide)
    (by rw [base,len]; decide)
  exact ⟨r,i,⟨a,mem,i,j,stay,run,steps,cycles⟩,top,banks empty,trace⟩

theorem tracedSeek (sk : SecretKey) (m : Message) (h : Hash) :
    ∃ r i, FirstSeek sk m h r ∧ StartupBanks r ∧ CommonPrefix h (treeState (tailEntry sk m)) r i := by
  obtain ⟨r,i,first,_,banks,trace⟩ := tracedSeekTop sk m h
  exact ⟨r,i,first,banks,trace⟩


theorem jointSeekTop (sk : SecretKey) (m : Message) (h : Hash) : ∃ r, FirstSeek sk m h r ∧ TopStart h (sk.extractLsb' 128 128) r ∧ StartupBanks r := by
  obtain ⟨r,_,first,top,banks,_⟩ := tracedSeekTop sk m h
  exact ⟨r,first,top,banks⟩

theorem jointSeek (sk : SecretKey) (m : Message) (h : Hash) : ∃ r, FirstSeek sk m h r ∧ StartupBanks r := by
  obtain ⟨r,first,_,banks⟩ := jointSeekTop sk m h
  exact ⟨r,first,banks⟩


theorem pricedReturnTop (sk : SecretKey) (m : Message) (h : Hash) :
    ∃ r t n, FirstSeek sk m h r ∧ TopStart h (sk.extractLsb' 128 128) r ∧ WalkReturn h r t ∧ n ≤ 4118992405 ∧
      Prefix image h firstCut (treeState (tailEntry sk m)) t n ∧ StartupBanks t := by
  obtain ⟨r,first,top,banks⟩ := jointSeekTop sk m h
  obtain ⟨i,j,stay,run,steps,_⟩ := first.run
  have cut := run 0
  rw [Nat.zero_add,evaluated_execute_zero] at cut
  have old : evalWithAnswerFn h (Riscv.execute Signer.image i (treeState (tailEntry sk m))) =
      { exit := .unfinished, state := r, cycles := j, compressions := 380724 } := cut
  have start := withinFirstCut stay (by rw [old] <;> rfl)
  rw [old] at start
  have walk := walk_loaded_writes liveBlocks.scan liveBlocks.hash liveBlocks.twins
    liveBlocks.batch.batch liveBlocks liveCall first.loaded
  obtain ⟨t,k,finish,room,path⟩ := (walk.bind (terminalLive h)).toPrefix cutSite
  exact ⟨r,t,i+k,first,top,finish,by omega,start.trans path,
    banks.move (finish.1.writes.fromSeek first.loaded)⟩

theorem pricedReturn (sk : SecretKey) (m : Message) (h : Hash) :
    ∃ r t n, FirstSeek sk m h r ∧ WalkReturn h r t ∧ n ≤ 4118992405 ∧
      Prefix image h firstCut (treeState (tailEntry sk m)) t n ∧ StartupBanks t := by
  obtain ⟨r,t,n,first,_,walk,cap,path,banks⟩ := pricedReturnTop sk m h
  exact ⟨r,t,n,first,walk,cap,path,banks⟩


theorem jointReturnTop (sk : SecretKey) (m : Message) (h : Hash) :
    ∃ r t n, FirstSeek sk m h r ∧ TopStart h (sk.extractLsb' 128 128) r ∧ WalkReturn h r t ∧ n ≤ 4118992405 ∧
      Prefix image h either (treeState (tailEntry sk m)) t n ∧ StartupBanks t := by
  obtain ⟨r,t,n,first,top,walk,cap,path,banks⟩ := pricedReturnTop sk m h
  exact ⟨r,t,n,first,top,walk,cap,(dualTrace path).1,banks⟩

theorem jointReturn (sk : SecretKey) (m : Message) (h : Hash) :
    ∃ r t n, FirstSeek sk m h r ∧ WalkReturn h r t ∧ n ≤ 4118992405 ∧
      Prefix image h either (treeState (tailEntry sk m)) t n ∧ StartupBanks t := by
  obtain ⟨r,t,n,first,_,walk,cap,path,banks⟩ := jointReturnTop sk m h
  exact ⟨r,t,n,first,walk,cap,path,banks⟩
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (seed)
open Uniform2752.Digest (Mark)
open Signer.Scan
open SignerLog (image sub)
open SignerLog.Scan.CapBootRange (either)
open SignerLog.Scan.TargetStages.CapSeed (seed_span)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open SignerLog.Scan.TargetStages.Retry.A5 (StartupBanks BankFrame)
variable {s tree z : MachineState} {μ : Mark}

theorem frameAfterCounts (d : Counted z μ s) (initial : BeforeSeed z z)
    (h : Hash) :
    ∃ u, Prefix image h either s u 3619 ∧ bootStop u ∧ BankFrame s u := by
  obtain ⟨t,run,narrow⟩ := NarrowRun.run d.pc
  have pc := narrow.pc
  have state := narrow.regs .x2 (by decide)
  have keep := narrow.frame
  have base := state.trans d.state
  have pre : BeforeSeed z t := by
    apply (initial.keep d.frame).keep
    intro a w
    apply keep
    rcases w with w | hist | hi
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at w
      rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · unfold Bitmap.Region at hist
      omega
    · omega
  let u := Seed.done t (h (seed z))
  have ready : Seed.Ready z h t u := Seed.ready base pre.same h
  have here : SignerLog.Scan.CapBootRange.Inside s :=
    SignerLog.Scan.CapBootRange.start (by rw [d.pc]; decide)
  have pathRun := ((SignerLog.Scan.CapBootRange.ordinary here run).sound h).1
  refine ⟨u,pathRun.trans (seed_span pc base pre h).1,ready.pc,?_⟩
  intro x lo hi
  exact (ready.high x (by omega)).trans (keep x (by omega))

theorem frameAfterChoice {input : ShrincsGolf.Input sub.sizes .sign} (h : Hash)
    (d : Chosen (initialState sub .sign input) μ tree) :
    ∃ u j, j ≤ 51860 ∧ Prefix image h either (tree.setPC 0x1018) u (j+3619) ∧
      bootStop u ∧ BankFrame tree u := by
  have same : initialState sub .sign input = initialState legacy2752 .sign input :=
    SignerLog.Scan.legacy_initial input
  rw [same] at d
  obtain ⟨s,j,_,cap,_,run,_,_,counts,_,frame⟩ := selected_counts (input := input) d
  obtain ⟨u,pathRun,out,kept⟩ := frameAfterCounts counts (BeforeSeed.initial input) h
  have here : SignerLog.Scan.CapBootRange.Inside (tree.setPC 0x1018) :=
    SignerLog.Scan.CapBootRange.start (by change SignerLog.Scan.CapBootRange.body 0x1018 = true; decide)
  obtain ⟨first,_⟩ := (SignerLog.Scan.CapBootRange.ordinary here run).sound h
  refine ⟨u,j,cap,first.trans pathRun,out,?_⟩
  exact BankFrame.trans (fun x lo _ => frame x (.inr (by omega))) kept

theorem banksAfterCounts (d : Counted z μ s) (initial : BeforeSeed z z)
    (banks : StartupBanks s) (h : Hash) :
    ∃ u, Prefix image h either s u 3619 ∧ bootStop u ∧ StartupBanks u := by
  obtain ⟨u,pre,stop,fr⟩ := frameAfterCounts d initial h
  exact ⟨u,pre,stop,banks.move fr⟩

theorem banksAfterChoice {input : ShrincsGolf.Input sub.sizes .sign} (h : Hash)
    (d : Chosen (initialState sub .sign input) μ tree) (banks : StartupBanks tree) :
    ∃ u j, j ≤ 51860 ∧ Prefix image h either (tree.setPC 0x1018) u (j+3619) ∧
      bootStop u ∧ StartupBanks u := by
  obtain ⟨u,j,cap,pre,stop,fr⟩ := frameAfterChoice (input := input) h d
  exact ⟨u,j,cap,pre,stop,banks.move fr⟩
end

#print axioms banksAfterChoice
end Alias29.U2752.LogCap.BootProof

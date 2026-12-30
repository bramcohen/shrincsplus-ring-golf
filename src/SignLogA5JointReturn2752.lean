import SignLogA5Joint2752
import SignLogA5DualTrace2752

/-! Retain both banks up to the physical top return. See SignLogA5Startup2752.md. -/
namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Entry (treeState)
open SignerLog (image sub)
open SignerLog.Scan.CapBootRange (either)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open SignerLog.HT3Walk (WalkReturn walk_loaded_writes liveBlocks liveCall terminalLive)
open SignerLog.HT3Clear (TopStart firstCut withinFirstCut cutSite dualTrace boundedJoint CommonPrefix)
open Signer.Scan (Chosen chosenPair)
open Signer.Scan.HT3.Opening (Roots)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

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

#print axioms tracedSeekTop

theorem jointSeekTop (sk : SecretKey) (m : Message) (h : Hash) : ∃ r, FirstSeek sk m h r ∧ TopStart h (sk.extractLsb' 128 128) r ∧ StartupBanks r := by
  obtain ⟨r,_,first,top,banks,_⟩ := tracedSeekTop sk m h
  exact ⟨r,first,top,banks⟩

theorem jointSeek (sk : SecretKey) (m : Message) (h : Hash) : ∃ r, FirstSeek sk m h r ∧ StartupBanks r := by
  obtain ⟨r,first,_,banks⟩ := jointSeekTop sk m h
  exact ⟨r,first,banks⟩

#print axioms jointSeekTop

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

#print axioms pricedReturnTop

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

#print axioms jointReturnTop

#print axioms pricedReturn
#print axioms tracedSeek
#print axioms jointSeek
#print axioms jointReturn
end Alias29.U2752.LogCap.BootProof

import SignLogBootWalk2752
import SignLogPhysicalBoot2752

/-! Live launch and walk from tree entry to 0x1010. See SignLogLiveWalk2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Clear
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Scan.CapBootRange (either)
open Scan.TargetStages.Issue (Prefix)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s : MachineState} {h : Hash} {k : Nat}

theorem withinPrefix (stay : Within h s k)
    (live : (evalWithAnswerFn h (Riscv.execute Signer.image k s)).exit = .unfinished) :
    Prefix image h either s (evalWithAnswerFn h (Riscv.execute Signer.image k s)).state k := by
  induction k generalizing s with
  | zero => rw [evaluated_execute_zero]; exact .refl
  | succ n ih =>
    have here := stay 0 (Nat.zero_lt_succ _)
    rw [evaluated_execute_zero] at here
    change Inside s at here
    have go : ¬ either s := by
      have lo := here.1
      rintro (pc|pc) <;> rw [pc] at lo <;> exact absurd lo (by decide)
    rcases hf : fetch Signer.image s with _ | i
    · rw [evaluated_fetch_none h n hf] at live
      cases live
    have op := (fetch_eq here).trans hf
    rcases Classical.em (i = .base .ECALL) with e|ne
    · subst i
      by_cases ok : s.getReg .x5 = 0 ∧ hashArgumentsValid s = true
      · have inner : Within h (writeHash s (h (hashInput s))) n := by
          intro j hj
          have a := stay (j+1) (by omega)
          rw [evaluated_hash_step h j hf ok.1 ok.2] at a
          exact a
        rw [evaluated_hash_step h n hf ok.1 ok.2,Execution.charge_exit] at live
        rw [evaluated_hash_step h n hf ok.1 ok.2]
        rw [Nat.succ_eq_add_one n, Nat.add_comm n 1]
        exact (Prefix.hash go op ok.1 ok.2).trans (ih inner live)
      by_cases halt : s.getReg .x5 = 1#64
      · rw [evaluated_halt h n hf halt] at live
        split at live <;> cases live
      by_cases mode : s.getReg .x5 = 0
      · have bad : hashArgumentsValid s = false := by
          cases e : hashArgumentsValid s
          · rfl
          · exact absurd ⟨mode,e⟩ ok
        rw [evaluated_ecall_rejected h n hf mode bad] at live
        cases live
      rw [evaluated_ecall_unsupported h n hf mode halt] at live
      cases live
    rcases hs : ordinaryStep s i with _ | t
    · rw [evaluated_ordinary_none h n hf ne hs] at live
      cases live
    have inner : Within h t n := by
      intro j hj
      have a := stay (j+1) (by omega)
      rw [evaluated_ordinary_step h j hf hs] at a
      exact a
    rw [evaluated_ordinary_step h n hf hs,Execution.charge_exit] at live
    rw [evaluated_ordinary_step h n hf hs]
    rw [Nat.succ_eq_add_one n, Nat.add_comm n 1]
    exact (Prefix.ordinary go op hs).trans (ih inner live)

#print axioms withinPrefix
end Alias29.U2752.SignerLog.HT3Clear

namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Entry (treeState)
open SignerLog (image sub)
open SignerLog.Scan.CapBootRange (either)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open SignerLog.HT3Walk (WalkReturn loadedReturn)
open SignerLog.HT3Clear (Within withinPrefix bounded_signer_caller BootCaller)
open Signer.Scan (Chosen chosenPair)
open Signer.Scan.HT3.Opening (Roots)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

structure FirstSeek (sk : SecretKey) (m : Message) (h : Hash) (r : MachineState) : Prop where
  loaded : HT3.Launch.Loaded .sign h (sk.extractLsb' 128 128) 0x1010 0x18d0 r
  caller : BootCaller (tailEntry sk m) r
  run : ∃ i j, Within h (treeState (tailEntry sk m)) i ∧
    LeafMark.Runs .sign h (treeState (tailEntry sk m)) r i j 380724 ∧
    i ≤ 31226465 ∧ j ≤ 89047877

theorem firstSeek (sk : SecretKey) (m : Message) (h : Hash) : ∃ r, FirstSeek sk m h r := by
  have inputs : (readBuffer (initialState sub .sign (sk,m)) 0 32,
      readBuffer (initialState sub .sign (sk,m)) 48 32) = (sk,m) :=
    (loaded (kg := Keygen.Image2752.image) (sg := image) (vf := Verifier.image)
      .sign (sk,m) SignerLog.size_lt_limit).inputs
  have key : readBuffer (treeState (tailEntry sk m)) 0 32 = sk := (Prod.mk.inj inputs).1
  obtain ⟨r,i,j,stay,run,steps,cycles,a,mem⟩ :=
    bounded_signer_caller (s := treeState (tailEntry sk m)) rfl rfl key h
  exact ⟨r,a,mem,i,j,stay,run,steps,cycles⟩

theorem topReturn (sk : SecretKey) (m : Message) (h : Hash) :
    ∃ r t n, FirstSeek sk m h r ∧ WalkReturn h r t ∧ n ≤ 4118992405 ∧
      Prefix image h either (treeState (tailEntry sk m)) t n := by
  obtain ⟨r,first⟩ := firstSeek sk m h
  obtain ⟨i,j,stay,run,steps,_⟩ := first.run
  have cut := run 0
  rw [Nat.zero_add,evaluated_execute_zero] at cut
  have old : evalWithAnswerFn h (Riscv.execute Signer.image i (treeState (tailEntry sk m))) =
      { exit := .unfinished, state := r, cycles := j, compressions := 380724 } := cut
  have start := withinPrefix stay (by rw [old] <;> rfl)
  rw [old] at start
  obtain ⟨t,k,finish,room,path⟩ := loadedReturn first.loaded
  exact ⟨r,t,i+k,first,finish,by omega,start.trans path⟩

def HitData : Prop :=
  ∀ sk m h r t n, FirstSeek sk m h r → WalkReturn h r t → n ≤ 4118992405 →
    Prefix image h either (treeState (tailEntry sk m)) t n → t.getReg .x10 ≠ 0 →
    Chosen (tailEntry sk m) (Signer.TopTokens.mark (chosenPair t)) t ∧
    t.getMem SignerLog.Log.LOG = 0 ∧
    (∀ x : Word, x = 16 ∨ x = 24 → t.getMem x = (tailEntry sk m).getMem x) ∧
    BootSpan (tailEntry sk m) t ∧ ∃ c, Roots t c

theorem physicalOfHit (data : HitData) : PhysicalTop := by
  intro sk m h
  obtain ⟨r,t,n,a,b,le,pre⟩ := topReturn sk m h
  exact ⟨t,n,by omega,pre,b.2.1,data sk m h r t n a b le pre⟩

#print axioms firstSeek
#print axioms topReturn
#print axioms physicalOfHit
end Alias29.U2752.LogCap.BootProof

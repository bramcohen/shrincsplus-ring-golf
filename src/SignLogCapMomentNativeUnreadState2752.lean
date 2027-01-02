import SignLogCapMomentNextUnread2752
import Uniform2752KeygenLaunch
import IssuedPaths
import EvaluatedHashStep
import EvaluatedOrdinaryStep

/-! Recover the machine state that supplies each causal request.
See docs/reduction/SharedNativeUnreadState2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open KeygenPath (selfRunUntil)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

private theorem nextUnread_query {α : Type} (known : KnownAnswers) (q : Query)
    (next : BitVec 256 → OracleComp HashSpec α) :
    nextUnread known (HashSpec.query q >>= next) =
      match known q with
      | none => some q
      | some a => nextUnread known (next a) := rfl

private theorem nextUnread_map {α β : Type} (known : KnownAnswers) (f : α → β)
    (prog : OracleComp HashSpec α) : nextUnread known (f <$> prog) = nextUnread known prog := by
  induction prog using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    change nextUnread known (f <$> (HashSpec.query q >>= cont)) = nextUnread known (HashSpec.query q >>= cont)
    have mapped : f <$> (HashSpec.query q >>= cont) = (HashSpec.query q >>= fun a => f <$> cont a) := by
      simp only [map_eq_bind_pure_comp,bind_assoc]
    rw [mapped,nextUnread_query,nextUnread_query]
    cases recorded : known q with
    | none => rfl
    | some a => exact ih a

/-- Replay only known answers, supplying the native state at the first absent answer. -/
def firstUnreadNative (im : Image) (stop : MachineState → Prop) (known : KnownAnswers) :
    ℕ → MachineState → Option (MachineState × Query)
  | 0, _ => none
  | k+1, s =>
    if stop s then none else
    match fetch im s with
    | none => none
    | some (.base .ECALL) =>
      if s.getReg .x5 = 0 && hashArgumentsValid s then
        match known (hashInput s) with
        | none => some (s,hashInput s)
        | some a => firstUnreadNative im stop known k (writeHash s a)
      else none
    | some inst => (ordinaryStep s inst).bind (firstUnreadNative im stop known k)

private theorem firstUnreadNative_ordinary {im : Image} {stop : MachineState → Prop} {known : KnownAnswers}
    {s : MachineState} {i : Instruction} {k : ℕ} (go : ¬ stop s) (fetched : fetch im s = some i)
    (nonHash : i ≠ .base .ECALL) :
    firstUnreadNative im stop known (k+1) s = (ordinaryStep s i).bind (firstUnreadNative im stop known k) := by
  cases i with
  | base op => cases op <;> first | exact (nonHash rfl).elim | simp [firstUnreadNative,go,fetched]
  | word op rd rs1 rs2 => simp [firstUnreadNative,go,fetched]
  | sraiw rd rs sh => simp [firstUnreadNative,go,fetched]

private theorem selfRunUntil_ordinary_reads {im : Image} {stop : MachineState → Prop} {known : KnownAnswers}
    {s : MachineState} {i : Instruction} {k : ℕ} (go : ¬ stop s) (fetched : fetch im s = some i)
    (nonHash : i ≠ .base .ECALL) :
    nextUnread known (selfRunUntil im stop (k+1) s) =
      (ordinaryStep s i).bind (fun t => nextUnread known (selfRunUntil im stop k t)) := by
  cases i with
  | base op =>
    cases op <;> first | exact (nonHash rfl).elim |
      (simp only [selfRunUntil,if_neg go,fetched]; split <;> simp [nextUnread_map,nextUnread])
  | word op rd rs1 rs2 =>
    simp only [selfRunUntil,if_neg go,fetched]
    split <;> simp [nextUnread_map,nextUnread]
  | sraiw rd rs sh =>
    simp only [selfRunUntil,if_neg go,fetched]
    split <;> simp [nextUnread_map,nextUnread]

/-- Dropping the state yields the original first-unread oracle fold. -/
theorem firstUnreadNative_query (im : Image) (stop : MachineState → Prop) (known : KnownAnswers) :
    ∀ k s, (firstUnreadNative im stop known k s).map Prod.snd =
      nextUnread known (selfRunUntil im stop k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    by_cases stopNow : stop s
    · simp [firstUnreadNative,selfRunUntil,stopNow,nextUnread]
    rcases fetched : fetch im s with _ | inst
    · simp [firstUnreadNative,selfRunUntil,stopNow,fetched,nextUnread]
    by_cases hash : inst = .base .ECALL
    · subst inst
      by_cases valid : (s.getReg .x5 = 0 && hashArgumentsValid s) = true
      · simp only [firstUnreadNative,selfRunUntil,if_neg stopNow,fetched,if_pos valid]
        change _ = nextUnread known (HashSpec.query (hashInput s) >>= _)
        rw [nextUnread_query]
        cases answer : known (hashInput s) with
        | none => rfl
        | some a =>
          simp only [Option.map_some,nextUnread_map]
          exact ih _
      · simp [firstUnreadNative,selfRunUntil,stopNow,fetched,valid,nextUnread]
    · rw [firstUnreadNative_ordinary stopNow fetched hash,selfRunUntil_ordinary_reads stopNow fetched hash]
      cases step : ordinaryStep s inst with
      | none => rfl
      | some t => exact ih t

/-- A successful replay identifies a valid HASH of the actual unfinished run. -/
theorem firstUnreadNative_physical (im : Image) (stop : MachineState → Prop)
    (known : KnownAnswers) (h : Hash) (agree : known.Agrees h) :
    ∀ {k s u q}, firstUnreadNative im stop known k s = some (u,q) →
      ∃ j < k, (evalWithAnswerFn h (execute im j s)).exit = .unfinished ∧
        (evalWithAnswerFn h (execute im j s)).state = u ∧ Issued.QueryAt im q u ∧ ¬ stop u := by
  intro k
  induction k with
  | zero => intro s u q found; cases found
  | succ k ih =>
    intro s u q found
    by_cases stopNow : stop s
    · simp [firstUnreadNative,stopNow] at found
    rcases fetched : fetch im s with _ | inst
    · simp [firstUnreadNative,stopNow,fetched] at found
    by_cases hash : inst = .base .ECALL
    · subst inst
      by_cases valid : (s.getReg .x5 = 0 && hashArgumentsValid s) = true
      · have fields := valid
        simp only [Bool.and_eq_true,decide_eq_true_eq] at fields
        simp only [firstUnreadNative,if_neg stopNow,fetched,if_pos valid] at found
        cases answer : known (hashInput s) with
        | none =>
          have same : some (s,hashInput s) = some (u,q) := by simpa only [answer] using found
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj same)
          exact ⟨0,Nat.zero_lt_succ _,rfl,rfl,⟨fetched,fields.1,fields.2,rfl⟩,stopNow⟩
        | some a =>
          have tail : firstUnreadNative im stop known k (writeHash s a) = some (u,q) := by
            simpa only [answer] using found
          obtain ⟨j,small,opened,state,op,inside⟩ := ih tail
          refine ⟨j+1,Nat.succ_lt_succ small,?_,?_,op,inside⟩
          · rw [evaluated_hash_step h j fetched fields.1 fields.2,agree _ _ answer,Execution.charge_exit]
            exact opened
          · rw [evaluated_hash_step h j fetched fields.1 fields.2,agree _ _ answer,Execution.charge_state]
            exact state
      · simp [firstUnreadNative,stopNow,fetched,valid] at found
    · rw [firstUnreadNative_ordinary stopNow fetched hash] at found
      cases step : ordinaryStep s inst with
      | none => simp [step] at found
      | some t =>
        have tail : firstUnreadNative im stop known k t = some (u,q) := by simpa only [step] using found
        obtain ⟨j,small,opened,state,op,inside⟩ := ih tail
        refine ⟨j+1,Nat.succ_lt_succ small,?_,?_,op,inside⟩
        · rw [evaluated_ordinary_step h j fetched step,Execution.charge_exit]
          exact opened
        · rw [evaluated_ordinary_step h j fetched step,Execution.charge_state]
          exact state

/-- A state-based site decoder now has the known-answer interface of the ordinal driver. -/
def nativeSiteDecoder {I : Type} (im : Image) (stop : MachineState → Prop) (k : ℕ) (s : MachineState)
    (tag : MachineState → Query → Option I) (known : KnownAnswers) (q : Query) : Option I := do
  let (v,p) ← firstUnreadNative im stop known k s
  if p = q then tag v q else none

theorem nativeSiteDecoder_at {I : Type} {im : Image} {stop : MachineState → Prop} {k : ℕ}
    {s v : MachineState} {known : KnownAnswers} {q : Query}
    (tag : MachineState → Query → Option I) (seen : firstUnreadNative im stop known k s = some (v,q)) :
    nativeSiteDecoder im stop k s tag known q = tag v q := by simp [nativeSiteDecoder,seen]

#print axioms firstUnreadNative_query
#print axioms firstUnreadNative_physical
#print axioms nativeSiteDecoder_at

end
end Alias29.U2752.LogCap.Price

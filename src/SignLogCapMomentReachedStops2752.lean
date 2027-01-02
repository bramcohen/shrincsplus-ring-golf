import SignLogCapMomentSharedOutput2752
import SignLogCapMomentSharedContinuation2752
import SignLogCapMomentSharedSheet2752

/-! SharedReachedStops2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Finset BigOperators
noncomputable section
set_option autoImplicit false
open Classical

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
namespace FreshCut
variable {D : Finset Query} (sk : SecretKey) {α : Type} (top : OracleComp HashSpec α) (m : Message)
  (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
  (mark0 : Message → (D → Option (BitVec 256)) → Mark)


variable {i : ℕ} {g g' : D → BitVec 256}

open Uniform2752.SignSheet15 (nextValAt quotes15)
open SignerLog.Scan.TargetStages.Issue.Opening (Typed)

def ReachedTail (i : ℕ) (j : Level) (c : K D) (s : Fin 3) (Y : ℝ) : Prop :=
  ∃ (Next : ℕ → Ctx D → MachineState → Prop) (last : ℕ) (A f : ℕ → ℝ),
    (∀ n, 0 ≤ A n) ∧ (∀ n, 0 ≤ f n) ∧
    Chain.back (last+1) A f (nextValAt quotes15 j : ℝ) 1 0 ≤ Y ∧
    let top := Top.root Top.scanFull sk
    let tree := keyedView tree0 top
    let mark := keyedView mark0 top
    let t := onTables sk tree0 mark0 m
    let strat := fun g => stratAt sub sk tree mark i (m, g)
    let r0 := fun g => kap sk top m tree0 mark0 i g = c ∧ t.live i g = some j ∧ t.kind i g = .shared ∧ strat g = s
    let R := blockRate BUDGET_SIGN
    let run := runC sk top m i r0
    let e0 := e0C sk top m i tree0 mark0 s
    let stop := StopC sk m i tree0 mark0 j Next
    let e := Chain.stageEnd run e0 stop
    let obs := Chain.stageObs run (obsC sk top m i r0) e0 stop
    let pass := fun n g => PassC sk m i tree0 mark0 j Next n (e (n+1) g) (run g (e (n+1) g))
    let fail := fun n g => FailC sk m i tree0 mark0 j n (e (n+1) g) (run g (e (n+1) g))
    let reach := fun n g => r0 g ∧ ∀ k, k < n → pass k g
    let factor := fun n g => R ^ ((run g (e (n+1) g)).1.compressions - (run g (e n g)).1.compressions)
    (∀ n, n < last+1 → ∀ g, reach n g → fail n g → j.val = 14 →
      ¬ readyOf sub sk tree mark ((m,g) : Sample D) (i+1) j.val
        (runState sub sk ((m,g) : Sample D) (e (n+1) g))) ∧
    (∀ n, n < last+1 → ∀ z,
        (𝔼 g, if obs n g = z ∧ reach n g ∧ pass n g then factor n g else 0) ≤
          A n * 𝔼 g, if obs n g = z ∧ reach n g then (1 : ℝ) else 0) ∧
    (∀ n, n < last+1 → ∀ z,
        (𝔼 g, if obs n g = z ∧ reach n g ∧ fail n g then factor n g else 0) ≤
          f n * 𝔼 g, if obs n g = z ∧ reach n g then (1 : ℝ) else 0) ∧
    (∀ g, reach (last+1) g → Typed (runState sub sk ((m,g) : Sample D) (e (last+1) g)))

theorem tail_of_reached (i : ℕ) (j : Level) (c : K D) (s : Fin 3) (Y : ℝ)
    (x : ReachedTail sk m tree0 mark0 i j c s Y) :
    TailEstimates sk m tree0 mark0 i j c s Y := by
  obtain ⟨Next,last,A,f,hA,hf,back,failed,passBound,failBound,typed⟩ := x
  refine ⟨Next,last+1,(nextValAt quotes15 j : ℝ),1,A,f,
    zero_le_one.trans (nextVal_ge_one j),zero_le_one,hA,hf,back,?_⟩
  intro topK tree mark t strat r0 V R run e0 stop e obs pass fail reach factor
  refine ⟨?_,passBound,failBound,?_⟩
  · intro n hn g hg bad
    let z : Sample D := (m,g)
    let T := e (n+1) g
    have live : liveAt sub sk tree mark i z = some j := hg.1.2.1
    by_cases final : j.val = 14
    · apply shared_successor_value_le_at_stop sk tree mark (t := T) live
      · intro r a b le op ready
        exact quietC sk topK m i r0 tree0 mark0 j s Next live n hg.2 a b le op (.inl ready)
      · by_cases fuel : CYCLE_LIMIT ≤ T
        · exact .inl fuel
        by_cases op : runOpen sub sk z T
        · right
          right
          have opened : openC T (run g T) := ⟨Nat.lt_of_not_ge fuel,op⟩
          have cut := (readyC_iff sk topK m i r0 tree0 mark0 j g
            (runState sub sk z T)).mp (Or.resolve_left bad (not_not.mpr opened))
          rcases cut with (same | reject) | (more | reject)
          · exact (failed n hn g hg bad final same).elim
          · exact reject.2
          · have lt : j.val + 1 < 15 := (LogCap.Ready.active more).1
            omega
          · exact reject.2
        · exact .inr (.inl op)
    · exact shared_successor_value_le sk tree mark live (fun eq => (final eq).elim)
  · intro g hg
    let z : Sample D := (m,g)
    let T := e (last+1) g
    have live : liveAt sub sk tree mark i z = some j := hg.1.2.1
    have opened : openC T (run g T) := (hg.2 last (Nat.lt_succ_self last)).1
    have result := shared_owner_output_unit sk tree mark (t := T) live opened.2
      opened.1.le (typed g hg) (fun _ a b le op =>
        quietC sk topK m i r0 tree0 mark0 j s Next live last
          (fun k hk => hg.2 k (Nat.lt_succ_of_lt hk)) a b le op)
    change blockRate BUDGET_SIGN ^ (feeAt sub sk tree mark (i+1) z - runBlocks sub sk z T) *
      (liveAt sub sk tree mark (i+1) z).elim 1 sheet15Flow.value ≤ 1
    rw [result.1, result.2, Nat.sub_self, pow_zero, one_mul] <;> exact le_rfl

#print axioms tail_of_reached
end FreshCut
end
end Alias29.U2752.LogCap.Price

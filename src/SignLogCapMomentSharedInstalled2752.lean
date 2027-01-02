import SignLogCapMomentSharedConcrete2752
import SignLogCapMomentSharedCyl2752

/-! Reached estimates with the installed coefficients and endpoint schedule.
See docs/reduction/ReachedSharedAssembly2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp RiscvZkvm.Rv64 Alias29.Contest
open SignerLog (sub)
open SignerLog.Scan.TargetStages.Issue.Opening (Typed)
open Uniform2752.Digest (Mark)
open Uniform2752.SignSheet15 (blockRate_pow_le_priceQ nextValAt quotes15 priceQ)
open Finset
open scoped BigOperators
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

namespace Chain

theorem back_output_mono {N : ℕ} {A f : ℕ → ℝ} {v lower upper : ℝ}
    (nonneg : ∀ k, 0 ≤ A k) (order : lower ≤ upper) (n : ℕ) :
    back N A f v lower n ≤ back N A f v upper n := by
  suffices key : ∀ k n, N - n = k → back N A f v lower n ≤ back N A f v upper n from key _ n rfl
  intro k
  induction k with
  | zero =>
    intro n hn
    rw [back_ge (by omega : ¬ n < N), back_ge (by omega : ¬ n < N)]
    exact order
  | succ k ih =>
    intro n hn
    rw [back_lt (by omega : n < N), back_lt (by omega : n < N)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (ih (n + 1) (by omega)) (nonneg n)) _

end Chain

namespace FreshCut

variable {D : Finset Query} (sk : SecretKey) (m : Message)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark)

/-- The pass and failure prices on the reached fibers of one shared class. -/
def InstalledSharedFiberPrices (i : ℕ) (j : Level) (c : K D) (s : Fin 3) : Prop :=
  let top := Top.root Top.scanFull sk
  let tree := keyedView tree0 top
  let mark := keyedView mark0 top
  let trace := onTables sk tree0 mark0 m
  let strat := fun g => stratAt sub sk tree mark i (m, g)
  let r0 := fun g => kap sk top m tree0 mark0 i g = c ∧
    trace.live i g = some j ∧ trace.kind i g = .shared ∧ strat g = s
  let Next := sharedNext sk m i tree0 mark0 j s
  let run := runC sk top m i r0
  let e0 := e0C sk top m i tree0 mark0 s
  let stop := StopC sk m i tree0 mark0 j Next
  let e := Chain.stageEnd run e0 stop
  let obs := Chain.stageObs run (obsC sk top m i r0) e0 stop
  let pass := fun n g => PassC sk m i tree0 mark0 j Next n (e (n+1) g) (run g (e (n+1) g))
  let fail := fun n g => FailC sk m i tree0 mark0 j n (e (n+1) g) (run g (e (n+1) g))
  let reach := fun n g => r0 g ∧ ∀ k, k < n → pass k g
  let factor := fun n g => blockRate BUDGET_SIGN ^
    ((run g (e (n+1) g)).1.compressions - (run g (e n g)).1.compressions)
  (∀ n, n < s.val + 1 → ∀ z,
    (𝔼 g, if obs n g = z ∧ reach n g ∧ pass n g then factor n g else 0) ≤
      sharedBackA s n * 𝔼 g, if obs n g = z ∧ reach n g then (1 : ℝ) else 0) ∧
  (∀ n, n < s.val + 1 → ∀ z,
    (𝔼 g, if obs n g = z ∧ reach n g ∧ fail n g then factor n g else 0) ≤
      sharedBackF s n * 𝔼 g, if obs n g = z ∧ reach n g then (1 : ℝ) else 0)

/-- The remaining conditional inputs on one reached shared class. -/
def InstalledSharedStages (i : ℕ) (j : Level) (c : K D) (s : Fin 3) : Prop :=
  let top := Top.root Top.scanFull sk
  let tree := keyedView tree0 top
  let mark := keyedView mark0 top
  let trace := onTables sk tree0 mark0 m
  let strat := fun g => stratAt sub sk tree mark i (m, g)
  let r0 := fun g => kap sk top m tree0 mark0 i g = c ∧
    trace.live i g = some j ∧ trace.kind i g = .shared ∧ strat g = s
  let Next := sharedNext sk m i tree0 mark0 j s
  let run := runC sk top m i r0
  let e0 := e0C sk top m i tree0 mark0 s
  let stop := StopC sk m i tree0 mark0 j Next
  let e := Chain.stageEnd run e0 stop
  let pass := fun n g => PassC sk m i tree0 mark0 j Next n (e (n+1) g) (run g (e (n+1) g))
  let fail := fun n g => FailC sk m i tree0 mark0 j n (e (n+1) g) (run g (e (n+1) g))
  let reach := fun n g => r0 g ∧ ∀ k, k < n → pass k g
  (∀ n, n < s.val + 1 → ∀ g, reach n g → fail n g → j.val = 14 →
    ¬ readyOf sub sk tree mark (m,g) (i+1) j.val (runState sub sk (m,g) (e (n+1) g))) ∧
  InstalledSharedFiberPrices sk m tree0 mark0 i j c s

theorem reached_tail_of_installed_stages (i : ℕ) (j : Level) (c : K D) (s : Fin 3)
    (bounds : InstalledSharedStages sk m tree0 mark0 i j c s) :
    ReachedTail sk m tree0 mark0 i j c s
      (sharedSlope j s * sharedWidthCap + sharedOffset j s) := by
  have output : (1 : ℝ) ≤ (priceQ 154 : ℝ) :=
    (one_le_pow₀ (blockRate_one BUDGET_SIGN)).trans (blockRate_pow_le_priceQ (n := 154) (by decide))
  have back := Chain.back_output_mono (N := s.val+1) (f := sharedBackF s)
    (v := (nextValAt quotes15 j : ℝ)) (sharedBackA_nonneg s) output 0
  rw [sharedBack_eq_aff j s] at back
  refine ⟨sharedNext sk m i tree0 mark0 j s, s.val, sharedBackA s, sharedBackF s,
    sharedBackA_nonneg s, sharedBackF_nonneg s, back, ?_⟩
  intro top tree mark trace strat r0 R run e0 stop e obs pass fail reach factor
  obtain ⟨noSame, passPrice, failPrice⟩ := bounds
  refine ⟨noSame, passPrice, failPrice, ?_⟩
  intro g reached
  have last := (reached.2 s.val (Nat.lt_succ_self _)).2.1
  change sharedNext sk m i tree0 mark0 j s s.val (ctxOf sk top m i r0 g)
    (runState sub sk (m,g) (e (s.val+1) g)) at last
  simpa only [sharedNext, if_neg (Nat.lt_irrefl s.val)] using last

/-- Feed the canonical reached stage bounds into the original-domain replay theorem. -/
theorem reached_inputs_of_installed_stages (i : ℕ) (j : Level)
    (bounds : ∀ c (s : Fin 3), (∃ g,
      kap sk (Top.root Top.scanFull sk) m tree0 mark0 i g = c ∧
      (onTables sk tree0 mark0 m).live i g = some j) →
        InstalledSharedStages sk m tree0 mark0 i j c s) :
    ReachedInputs sk m tree0 mark0 i j :=
  fun c s witness => reached_tail_of_installed_stages sk m tree0 mark0 i j c s (bounds c s witness)

#print axioms Chain.back_output_mono
#print axioms reached_tail_of_installed_stages
#print axioms reached_inputs_of_installed_stages

end FreshCut
end
end Alias29.U2752.LogCap.Price

import SignLogCapMomentChain2752
import SignLogCapMomentCylinder2752
import SignLogCapMomentScanBoundary2752

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (sub)
open Uniform2752.Digest (Mark)
open Finset Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace FreshStageStops

abbrev Test := ℕ → Riscv.Execution → Prop

def abortAt (abort : Test) (n : ℕ) (result : Riscv.Execution) : Prop :=
  n = CYCLE_LIMIT ∨ abort n result

def stopAt (abort : Test) (pass : ℕ → Test) (k n : ℕ) (result : Riscv.Execution) : Prop :=
  abortAt abort n result ∨ pass k n result

variable {D : Finset Query}
variable (run : (D → BitVec 256) → ℕ → Riscv.Execution)
variable (scan : (D → BitVec 256) → Fin (CYCLE_LIMIT + 1))
variable (abort : Test) (pass : ℕ → Test)

def endAt (k : ℕ) (g : D → BitVec 256) : ℕ :=
  Chain.stageEnd run (fun h => (scan h).val) (stopAt abort pass) k g

theorem endAt_le_limit (k : ℕ) (g : D → BitVec 256) :
    endAt run scan abort pass k g ≤ CYCLE_LIMIT := by
  induction k with
  | zero => exact Nat.le_of_lt_succ (scan g).isLt
  | succ k ih =>
    change Chain.firstAfter run (stopAt abort pass k) (endAt run scan abort pass k g) g ≤ _
    by_contra! late
    exact Chain.firstAfter_min run ih late (Or.inl (Or.inl rfl))

theorem endAt_next_hits (k : ℕ) (g : D → BitVec 256) :
    stopAt abort pass k (endAt run scan abort pass (k + 1) g)
      (run g (endAt run scan abort pass (k + 1) g)) := by
  change stopAt abort pass k
    (Chain.firstAfter run (stopAt abort pass k) (endAt run scan abort pass k g) g) _
  exact Chain.firstAfter_spec run ⟨CYCLE_LIMIT, endAt_le_limit run scan abort pass k g,
    Or.inl (Or.inl rfl)⟩

def stageTime (k : ℕ) (g : D → BitVec 256) : Fin (CYCLE_LIMIT + 1) :=
  ⟨endAt run scan abort pass k g, Nat.lt_succ_of_le (endAt_le_limit run scan abort pass k g)⟩

def times : StageTimes D where
  tScan := scan
  tHT2 := stageTime run scan abort pass 1
  tHT1 := stageTime run scan abort pass 2
  tHT0 := stageTime run scan abort pass 3
  tOwn := stageTime run scan abort pass 4
  mono1 g := Chain.le_firstAfter run (stopAt abort pass 0) _ g
  mono2 g := Chain.le_firstAfter run (stopAt abort pass 1) _ g
  mono3 g := Chain.le_firstAfter run (stopAt abort pass 2) _ g
  mono4 g := Chain.le_firstAfter run (stopAt abort pass 3) _ g

theorem endAt_next_replay (k : ℕ) {g₁ g₂ : D → BitVec 256}
    (start_eq : endAt run scan abort pass k g₂ = endAt run scan abort pass k g₁)
    (prefix_eq : ∀ n ≤ endAt run scan abort pass (k + 1) g₁, run g₂ n = run g₁ n) :
    endAt run scan abort pass (k + 1) g₂ = endAt run scan abort pass (k + 1) g₁ := by
  change Chain.firstAfter run (stopAt abort pass k) (endAt run scan abort pass k g₂) g₂ =
    Chain.firstAfter run (stopAt abort pass k) (endAt run scan abort pass k g₁) g₁
  rw [start_eq]
  exact Chain.firstAfter_eq_of_prefix run
    ⟨CYCLE_LIMIT, endAt_le_limit run scan abort pass k g₁, Or.inl (Or.inl rfl)⟩
    (fun n hn => (prefix_eq n hn).symm)

theorem stageTime_next_replay (k : ℕ) {g₁ g₂ : D → BitVec 256}
    (start_eq : stageTime run scan abort pass k g₂ = stageTime run scan abort pass k g₁)
    (prefix_eq : ∀ n ≤ (stageTime run scan abort pass (k + 1) g₁).val, run g₂ n = run g₁ n) :
    stageTime run scan abort pass (k + 1) g₂ = stageTime run scan abort pass (k + 1) g₁ :=
  Fin.ext (endAt_next_replay run scan abort pass k (congrArg Fin.val start_eq) prefix_eq)

def succeeds (k : ℕ) (g : D → BitVec 256) : Prop :=
  let n := endAt run scan abort pass (k + 1) g
  pass k n (run g n) ∧ ¬ abortAt abort n (run g n)

theorem succeeds_congr (k : ℕ) {g₁ g₂ : D → BitVec 256}
    (time_eq : stageTime run scan abort pass (k + 1) g₂ =
      stageTime run scan abort pass (k + 1) g₁)
    (run_eq : run g₁ (endAt run scan abort pass (k + 1) g₁) =
      run g₂ (endAt run scan abort pass (k + 1) g₂)) :
    succeeds run scan abort pass k g₁ ↔ succeeds run scan abort pass k g₂ := by
  have end_eq : endAt run scan abort pass (k + 1) g₂ =
      endAt run scan abort pass (k + 1) g₁ := congrArg Fin.val time_eq
  simp only [succeeds]
  rw [← run_eq, end_eq]

theorem endAt_eq_of_abort (k : ℕ) (g : D → BitVec 256)
    (at_abort : abortAt abort (endAt run scan abort pass k g) (run g (endAt run scan abort pass k g))) :
    endAt run scan abort pass (k + 1) g = endAt run scan abort pass k g := by
  change Chain.firstAfter run (stopAt abort pass k) (endAt run scan abort pass k g) g = _
  apply le_antisymm _ (Chain.le_firstAfter run (stopAt abort pass k) _ g)
  by_contra! late
  exact Chain.firstAfter_min run le_rfl late (Or.inl at_abort)

theorem endAt_eq_after_failure (k d : ℕ) (g : D → BitVec 256)
    (failed : ¬ succeeds run scan abort pass k g) :
    endAt run scan abort pass (k + 1 + d) g = endAt run scan abort pass (k + 1) g := by
  have at_abort : abortAt abort (endAt run scan abort pass (k + 1) g)
      (run g (endAt run scan abort pass (k + 1) g)) := by
    rcases endAt_next_hits run scan abort pass k g with aborted | passed
    · exact aborted
    · by_contra clean
      exact failed ⟨passed, clean⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    have later_abort : abortAt abort (endAt run scan abort pass (k + 1 + d) g)
        (run g (endAt run scan abort pass (k + 1 + d) g)) := by rw [ih]; exact at_abort
    exact (endAt_eq_of_abort run scan abort pass (k + 1 + d) g later_abort).trans ih

variable (sk : SecretKey) (tree : Sample D → MachineState) (mark : Sample D → Mark)
variable (m : Message) (i : ℕ)

def scanTime (g : D → BitVec 256) : Fin (CYCLE_LIMIT + 1) :=
  ⟨min CYCLE_LIMIT (cutTime sub sk (readyOf sub sk tree mark) i (m, g) + 13),
    Nat.lt_succ_of_le (min_le_left ..)⟩

theorem scanTime_congr {g₁ g₂ : D → BitVec 256}
    (cut_eq : cutTime sub sk (readyOf sub sk tree mark) i (m, g₂) =
      cutTime sub sk (readyOf sub sk tree mark) i (m, g₁)) :
    scanTime sk tree mark m i g₂ = scanTime sk tree mark m i g₁ := by
  apply Fin.ext
  simp only [scanTime, cut_eq]

theorem scanTime_live {j : Level} {g : D → BitVec 256}
    (live : liveAt sub sk tree mark i (m, g) = some j)
    (terminal : ¬ runOpen sub sk (m, g) CYCLE_LIMIT) :
    let n := (scanTime sk tree mark m i g).val
    cutTime sub sk (readyOf sub sk tree mark) i (m, g) ≤ n ∧
      scanQuery sub sk i (m, g) ∈ readBefore sub sk m n g ∧
      runOpen sub sk (m, g) n ∧ runBlocks sub sk (m, g) n = feeAt sub sk tree mark i (m, g) + 1 := by
  have fit := liveScan_fits_of_terminal sk tree mark m g live terminal
  dsimp only [scanTime]
  rw [min_eq_right fit.le]
  exact ⟨Nat.le_add_right .., liveScan_boundary sk tree mark m g live⟩

theorem traceCyl_of_first_hits {α : Type} (top : OracleComp HashSpec α) (j : Level)
    (S_key : Finset D) (v_key : S_key → BitVec 256) (tree₀ : MachineState) (mark₀ : Mark)
    (terminal : ∀ g, ¬ runOpen sub sk (m, g) CYCLE_LIMIT)
    (coverage : ∀ n g, n ≤ CYCLE_LIMIT → ∀ q ∈ readBefore sub sk m n g, q ∈ D)
    (key_read : ∀ g₁ g₂, Cyl S_key v_key g₁ → Cyl S_key v_key g₂ →
      keyRead top (m, g₁) = keyRead top (m, g₂) ∧
      (∀ q : D, (q : Query) ∈ keyRead top (m, g₁) → q ∈ S_key))
    (key_const : ∀ g, Cyl S_key v_key g → tree (m, g) = tree₀ ∧ mark (m, g) = mark₀)
    (ready_local : ∀ k ≤ i, ∀ n ≤ CYCLE_LIMIT, ∀ g₁ g₂,
      Cyl S_key v_key g₁ → Cyl S_key v_key g₂ →
      runAt sub sk (m, g₁) n = runAt sub sk (m, g₂) n →
      (∀ l fs, LogCap.ScanAt (entryOf sub sk (m, g₁)) (tree (m, g₁)) (hashOf (m, g₁))
          (mark (m, g₁)) fs k l (runState sub sk (m, g₁) n) ↔
        LogCap.ScanAt (entryOf sub sk (m, g₂)) (tree (m, g₂)) (hashOf (m, g₂))
          (mark (m, g₂)) fs k l (runState sub sk (m, g₂) n)))
    (query_key : ∀ g₁ g₂, Cyl S_key v_key g₁ → Cyl S_key v_key g₂ →
      scanQuery sub sk i (m, g₁) = scanQuery sub sk i (m, g₂)) :
    let exec := fun (g : D → BitVec 256) (n : ℕ) => runAt sub sk (m, g) n
    let scan := scanTime sk tree mark m i
    StageTraceCyl sub sk tree mark top m i j S_key v_key tree₀ mark₀
      (times exec scan abort pass)
      (succeeds exec scan abort pass 0) (succeeds exec scan abort pass 1)
      (succeeds exec scan abort pass 2) := by
  let exec := fun (g : D → BitVec 256) (n : ℕ) => runAt sub sk (m, g) n
  let scan := scanTime sk tree mark m i
  refine {
    hcov := coverage
    hkey_read := key_read
    hkey_const := key_const
    hscanAt_local := ready_local
    hscanQuery_key := query_key
    hscan_in_tScan := ?_
    htScan_ge := ?_
    hstop_scan := fun _ _ => scanTime_congr sk tree mark m i
    hstop_ht2 := fun _ _ => stageTime_next_replay exec scan abort pass 0
    hstop_ht1 := fun _ _ => stageTime_next_replay exec scan abort pass 1
    hstop_ht0 := fun _ _ => stageTime_next_replay exec scan abort pass 2
    hsucc3_meas := fun _ _ => succeeds_congr exec scan abort pass 0
    hsucc2_meas := fun _ _ => succeeds_congr exec scan abort pass 1
    hsucc1_meas := fun _ _ => succeeds_congr exec scan abort pass 2 }
  · intro g _ live
    exact (scanTime_live sk tree mark m i live (terminal g)).2.1
  · intro g _ live
    exact (scanTime_live sk tree mark m i live (terminal g)).1

#print axioms endAt_le_limit
#print axioms endAt_next_hits
#print axioms endAt_next_replay
#print axioms stageTime_next_replay
#print axioms succeeds_congr
#print axioms endAt_eq_of_abort
#print axioms endAt_eq_after_failure
#print axioms scanTime_congr
#print axioms scanTime_live
#print axioms traceCyl_of_first_hits
end FreshStageStops
end
end Alias29.U2752.LogCap.Price

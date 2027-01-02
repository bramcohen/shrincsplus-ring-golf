import SignLogCapMomentFreshConcrete2752
import SignLogCapMomentObs2752
import SignLogCapMomentPrefix2752
import SignLogCapScan2752
import EvaluatedExecuteSplit

/-! The concrete initial scan boundary for the fresh-stage cylinders.
See docs/reduction/FreshScanBoundary2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp Alias29.Contest RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (sub)
open Uniform2752.Digest (Mark)
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

/-- A query issued by a continuation of an unfinished run is issued by the full run. -/
theorem calls_execute_continue (im : Image) (h : Hash) :
    ∀ (n : ℕ) (s : MachineState) (k : ℕ) (q : Query),
      (evalWithAnswerFn h (execute im n s)).exit = .unfinished →
      q ∈ Uniform2752.Asked.calls h (execute im k (evalWithAnswerFn h (execute im n s)).state) →
      q ∈ Uniform2752.Asked.calls h (execute im (n+k) s) := by
  intro n
  induction n with
  | zero =>
    intro s k q _ hq
    simpa [evaluated_execute_zero] using hq
  | succ n ih =>
    intro s k q open_ hq
    rw [show n + 1 + k = (n + k) + 1 by omega]
    rcases fetched : fetch im s with _ | inst
    · rw [evaluated_fetch_none h n fetched] at open_
      cases open_
    · by_cases hashOp : inst = .base .ECALL
      · subst inst
        by_cases valid : s.getReg .x5 = 0 ∧ hashArgumentsValid s = true
        · rw [evaluated_hash_step h n fetched valid.1 valid.2] at open_ hq
          rw [execute_hash (n+k) fetched valid.1 valid.2, calls_query_bind, calls_map]
          exact List.mem_cons_of_mem _ (ih _ k q open_ hq)
        · by_cases halt : s.getReg .x5 = 1#64
          · rw [evaluated_halt h n fetched halt] at open_
            split at open_ <;> cases open_
          · by_cases mode : s.getReg .x5 = 0
            · have rejected : hashArgumentsValid s = false := by
                cases validArg : hashArgumentsValid s
                · rfl
                · exact absurd ⟨mode, validArg⟩ valid
              rw [evaluated_ecall_rejected h n fetched mode rejected] at open_
              cases open_
            · rw [evaluated_ecall_unsupported h n fetched mode halt] at open_
              cases open_
      · rcases stepped : ordinaryStep s inst with _ | t
        · rw [evaluated_ordinary_none h n fetched hashOp stepped] at open_
          cases open_
        · rw [evaluated_ordinary_step h n fetched stepped] at open_ hq
          rw [execute_ordinary (n+k) fetched stepped, calls_map]
          exact ih t k q open_ hq

variable {D : Finset Query} (sk : SecretKey) (tree : Sample D → MachineState)
    (mark : Sample D → Mark) (m : Message) (g : D → BitVec 256)

/-- The first 13 steps after an installed live cut issue its scan query and charge one block. -/
theorem liveScan_boundary {i : ℕ} {j : Level}
    (live : liveAt sub sk tree mark i (m,g) = some j) :
    let n := cutTime sub sk (readyOf sub sk tree mark) i (m,g)
    scanQuery sub sk i (m,g) ∈ readBefore sub sk m (n+13) g ∧
      runOpen sub sk (m,g) (n+13) ∧
      runBlocks sub sk (m,g) (n+13) = feeAt sub sk tree mark i (m,g) + 1 := by
  let x : Sample D := (m,g)
  let n := cutTime sub sk (readyOf sub sk tree mark) i x
  let h := hashOf x
  let t := cutState sub sk tree mark i x
  have status := Cuts.segment_status (L := CYCLE_LIMIT) (readyOf sub sk tree mark)
    (runOpen sub sk) (runState sub sk) x i j live
  obtain ⟨_, open_, ⟨fs, ready⟩⟩ := Cuts.cut_ready status
  have scan := LogCap.call ready
  have localCalls :
      scanQuery sub sk i x ∈ Uniform2752.Asked.calls h (execute (sub.image .sign) 13 t) := by
    change SaltWire.index (entryOf sub sk x) h i ∈
      Uniform2752.Asked.calls h (execute (sub.image .sign) (1+12) t)
    rw [scan.prep.execute 1, calls_map,
      execute_hash 0 scan.atHash.op scan.atHash.mode scan.atHash.valid,
      calls_query_bind, scan.atHash.input]
    exact List.mem_cons_self ..
  have localOpen : (evalWithAnswerFn h (execute (sub.image .sign) 13 t)).exit = .unfinished := by
    rw [show 13 = 0+1+12 by decide, scan.execute h 0] <;> rfl
  have localBlocks : (evalWithAnswerFn h (execute (sub.image .sign) 13 t)).compressions = 1 := by
    rw [show 13 = 0+1+12 by decide, scan.execute h 0] <;> rfl
  have full : runAt sub sk x (n+13) =
      (evalWithAnswerFn h (execute (sub.image .sign) 13 t)).charge
        (runAt sub sk x n).cycles (runAt sub sk x n).compressions := by
    change evalWithAnswerFn h (execute (sub.image .sign) (n+13) (entryOf sub sk x)) = _
    rw [evaluated_execute_split]
    exact if_pos open_
  change scanQuery sub sk i x ∈ readBefore sub sk m (n+13) g ∧
    runOpen sub sk x (n+13) ∧ runBlocks sub sk x (n+13) = feeAt sub sk tree mark i x + 1
  refine ⟨calls_execute_continue (sub.image .sign) h n (entryOf sub sk x) 13 _ open_ localCalls,
    ?_, ?_⟩
  · change (runAt sub sk x (n+13)).exit = .unfinished
    rw [full]
    exact localOpen
  · change (runAt sub sk x (n+13)).compressions = _
    rw [full, feeAt_live sk tree mark live]
    change (runAt sub sk x n).compressions +
      (evalWithAnswerFn h (execute (sub.image .sign) 13 t)).compressions =
        (runAt sub sk x n).compressions + 1
    rw [localBlocks]

theorem liveScan_fits_of_terminal {i : ℕ} {j : Level}
    (live : liveAt sub sk tree mark i (m,g) = some j)
    (terminal : ¬ runOpen sub sk (m,g) CYCLE_LIMIT) :
    cutTime sub sk (readyOf sub sk tree mark) i (m,g) + 13 < CYCLE_LIMIT := by
  let x : Sample D := (m,g)
  by_contra! late
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le late
  have openEnd := (liveScan_boundary sk tree mark m g live).2.1
  rw [hk] at openEnd
  have stable : runAt sub sk x (CYCLE_LIMIT+k) = runAt sub sk x CYCLE_LIMIT :=
    evaluated_execute_stable (sub.image .sign) (hashOf x) CYCLE_LIMIT (entryOf sub sk x) k terminal
  exact terminal (by simpa only [runOpen, stable] using openEnd)

#print axioms calls_execute_continue
#print axioms liveScan_boundary
#print axioms liveScan_fits_of_terminal

end
end Alias29.U2752.LogCap.Price

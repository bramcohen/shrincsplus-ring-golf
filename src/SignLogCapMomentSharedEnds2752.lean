import SignLogCapMomentSharedStages2752
import SignLogCapMomentSharedOutput2752
import SignLogCapMomentSharedContinuation2752

/-! Installed shared stage ends. See docs/reduction/SharedReplayStageEnds2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp RiscvZkvm.Rv64 Alias29.Contest
open SignerLog (sub)
open SignerLog.Scan.TargetStages.Issue.Opening (Typed)
open Uniform2752.Digest (Mark)
open Uniform2752.SignSheet15 (nextValAt quotes15 priceQ)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

variable {D : Finset Query} (sk : SecretKey) {α : Type} (top : OracleComp HashSpec α)
    (m : Message) (i : ℕ) (r0 : (D → BitVec 256) → Prop)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark)
    (j : Level) (s : Fin 3)

/-- An HT pass enters the next row. The final pass is a typed Owner return. -/
def sharedNext (n : ℕ) (c : Ctx D) (v : MachineState) : Prop :=
  if n < s.val then
    StageEnd (zM sk m) (tree0 m c.1) (repHash sk m i c) (mark0 m c.1)
      i j.val (layerOfNat (s.val - n - 1)) v
  else Typed v

theorem sharedNext_iff_stageEnd {g : D → BitVec 256} {n : ℕ} (hn : n < s.val) (v : MachineState) :
    sharedNext sk m i tree0 mark0 j s n (ctxOf sk top m i r0 g) v ↔
      StageEnd (entryOf sub sk (m, g)) (keyedView tree0 top (m, g)) (hashOf ((m, g) : Sample D))
        (keyedView mark0 top (m, g)) i j.val (layerOfNat (s.val - n - 1)) v := by
  unfold sharedNext
  rw [if_pos hn]
  have seed := seed_agree sk top m i r0 g
  have index := index_agree sk top m i r0 g
  constructor
  · rintro ⟨fs, old, d, p, scan, sel, following, tables⟩
    exact ⟨fs, old, d, p, scanAt_congr seed.symm scan, by rw [index]; exact sel, following, tables⟩
  · rintro ⟨fs, old, d, p, scan, sel, following, tables⟩
    exact ⟨fs, old, d, p, scanAt_congr seed scan, by rw [← index]; exact sel, following, tables⟩

/-- Output bound at the last pass of the installed shared stage schedule. -/
theorem shared_tail_owner_price {g : D → BitVec 256}
    (live : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i (m, g) = some j) :
    let run := runC sk top m i r0
    let e0 := e0C sk top m i tree0 mark0 s
    let Next := sharedNext sk m i tree0 mark0 j s
    let e := Chain.stageEnd run e0 (StopC sk m i tree0 mark0 j Next)
    (∀ k, k < s.val + 1 → PassC sk m i tree0 mark0 j Next k (e (k + 1) g) (run g (e (k + 1) g))) →
    blockRate BUDGET_SIGN ^
        (feeAt sub sk (keyedView tree0 top) (keyedView mark0 top) (i + 1) (m, g) -
          (run g (e (s.val + 1) g)).1.compressions) *
      (liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) (i + 1) (m, g)).elim
        1 sheet15Flow.value ≤ (priceQ 154 : ℝ) := by
  intro run e0 Next e pass
  let t := e (s.val + 1) g
  have last := pass s.val (Nat.lt_succ_self _)
  have open_ : openC t (run g t) := last.1
  have final : Typed (runState sub sk (m, g) t) := by
    have part := last.2.1
    change sharedNext sk m i tree0 mark0 j s s.val (ctxOf sk top m i r0 g)
      (runState sub sk (m, g) t) at part
    simpa only [sharedNext, if_neg (Nat.lt_irrefl s.val)] using part
  have quiet := quietC sk top m i r0 tree0 mark0 j s Next live s.val
    (fun k hk => pass k (hk.trans (Nat.lt_succ_self _)))
  have end_ := shared_owner_output_unit sk (keyedView tree0 top) (keyedView mark0 top)
    live open_.2 open_.1.le final quiet
  exact shared_owner_output_price sk (keyedView tree0 top) (keyedView mark0 top) end_

/-- A stage failure needs a local same-level Ready check only at level 14. -/
theorem shared_tail_fail_value {g : D → BitVec 256} {n : ℕ}
    (live : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i (m, g) = some j) :
    let run := runC sk top m i r0
    let e0 := e0C sk top m i tree0 mark0 s
    let Next := sharedNext sk m i tree0 mark0 j s
    let e := Chain.stageEnd run e0 (StopC sk m i tree0 mark0 j Next)
    let t := e (n + 1) g
    (∀ k, k < n → PassC sk m i tree0 mark0 j Next k (e (k + 1) g) (run g (e (k + 1) g))) →
    FailC sk m i tree0 mark0 j n t (run g t) →
    (j.val = 14 →
      ¬ readyOf sub sk (keyedView tree0 top) (keyedView mark0 top) (m, g)
        (i + 1) j.val (runState sub sk (m, g) t)) →
    (liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) (i + 1) (m, g)).elim
      1 sheet15Flow.value ≤ (nextValAt quotes15 j : ℝ) := by
  intro run e0 Next e t pass fail last
  by_cases final : j.val = 14
  · have stop : CYCLE_LIMIT ≤ t ∨ ¬ runOpen sub sk (m, g) t ∨
        (runState sub sk (m, g) t).pc = 0x136c := by
      rcases fail with closed | cut
      · by_cases fuel : CYCLE_LIMIT ≤ t
        · exact Or.inl fuel
        · exact Or.inr (Or.inl (fun op => closed ⟨Nat.lt_of_not_ge fuel, op⟩))
      · have cases_ := (readyC_iff sk top m i r0 tree0 mark0 j g _).mp cut
        rcases cases_ with (same | ⟨_, pc⟩) | (raised | ⟨_, pc⟩)
        · exact False.elim (last final same)
        · exact Or.inr (Or.inr pc)
        · have small := (LogCap.Ready.active raised).1
          omega
        · exact Or.inr (Or.inr pc)
    have quiet := quietC sk top m i r0 tree0 mark0 j s Next live n pass
    exact shared_successor_value_le_at_stop sk (keyedView tree0 top) (keyedView mark0 top) live
      (fun r later before cap op rd => quiet r later before cap op (Or.inl rd)) stop
  · exact shared_successor_value_le sk (keyedView tree0 top) (keyedView mark0 top) live
      (fun h => absurd h final)

#print axioms sharedNext_iff_stageEnd
#print axioms shared_tail_owner_price
#print axioms shared_tail_fail_value

end
end Alias29.U2752.LogCap.Price

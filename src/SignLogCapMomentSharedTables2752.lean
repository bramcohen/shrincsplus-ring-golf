import SignLogCapMomentSharedTail2752

/-! LiveReplayTables2752. -/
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

open Uniform2752.Digest (acceptance)
open Uniform2752.SignSheet15 (rate15 blockRate_lt_rate15)
open Uniform2752.PhysSheet (mStrat)

structure SharedInputs (i : ℕ) (j : Level) where
  slope : Fin 3 → ℝ
  offset : Fin 3 → ℝ
  cap : Fin 3 → ℝ
  mean : Fin 3 → ℝ
  hs : ∀ s, 0 ≤ slope s
  hu : ∀ s, 0 ≤ offset s
  hz : ∀ s, cap s ≤ (6 / 5 : ℝ) * mean s
  hy : ∀ s, 0 ≤ slope s * cap s + offset s
  scalar : (rate15 : ℝ) * (acceptance : ℝ) * ((6 * (j.val : ℝ) / 5) *
      ∑ s : Fin 3, (mStrat s.val : ℝ) * (slope s * mean s + offset s) * sharedPrefixPrice s) ≤
      sheet15Flow.shared j
  tails : ∀ c (s : Fin 3), (∃ g,
      kap sk (Top.root Top.scanFull sk) m tree0 mark0 i g = c ∧
        (onTables sk tree0 mark0 m).live i g = some j) →
    TailEstimates sk m tree0 mark0 i j c s (slope s * cap s + offset s)

theorem shared_on_tables_of_unread (i : ℕ) (hi : i < 2^25) (j : Level)
    (done : images2752.Termination)
    (cover : footprint (liftM (sub.run .sign (sk,m)) : OracleComp World _) ⊆ D)
    (unread : LiveCutUnread sk m tree0 mark0 i j)
    (x : SharedInputs sk m tree0 mark0 i j) :
    let t := onTables sk tree0 mark0 m
    part sheet15Flow t i j .shared ≤ weight t i j * sheet15Flow.shared j := by
  intro t
  by_cases h : ∃ g, t.live i g = some j
  case neg => exact zero_on_dead t i j _ _ h
  obtain ⟨q,valid⟩ := live_keys sk m tree0 mark0 i j done cover h
  let top := Top.root Top.scanFull sk
  exact shared_of_unread sheet15Flow t (i := i) (j := j)
    (kap sk top m tree0 mark0 i) (q i j) (b0C sk top m tree0 mark0 i)
    (markC sk top m tree0 mark0 i) (fsC sk top m tree0 mark0 i)
    (fun g => stratAt sub sk (keyedView tree0 top) (keyedView mark0 top) i (m,g))
    (rate15 : ℝ) sharedPrefixPrice x.slope x.offset x.cap x.mean
    ((zero_le_one.trans (blockRate_one _)).trans (le_of_lt blockRate_lt_rate15))
    sharedPrefixPrice_nonneg x.hs x.hu x.hz x.hy
    (live_class_update_of_unread sk m tree0 mark0 i j unread q valid)
    (cut_hconst i j) (cut_hlive i j)
    (fun c s hex => shared_tail_price sk m tree0 mark0 i hi j c s _ q valid (x.tails c s hex))
    x.scalar

theorem shared_on_tables (i : ℕ) (hi : i < 2^25) (j : Level)
    (done : images2752.Termination)
    (cover : footprint (liftM (sub.run .sign (sk,m)) : OracleComp World _) ⊆ D)
    (entry : ∀ g : D → BitVec 256,
      liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk))
        (keyedView mark0 (Top.root Top.scanFull sk)) i ((m, g) : Sample D) = some j →
      EntryGap sk (Top.root Top.scanFull sk) m tree0 mark0 g)
    (step : ∀ g : D → BitVec 256,
      liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk))
        (keyedView mark0 (Top.root Top.scanFull sk)) i ((m, g) : Sample D) = some j →
      StepGap sk (Top.root Top.scanFull sk) m tree0 mark0 g)
    (x : SharedInputs sk m tree0 mark0 i j) :
    let t := onTables sk tree0 mark0 m
    part sheet15Flow t i j .shared ≤ weight t i j * sheet15Flow.shared j := by
  exact shared_on_tables_of_unread sk m tree0 mark0 i hi j done cover
    (fun g live => hunread_of_gaps (entry g live) (step g live) live) x

#print axioms shared_on_tables
#print axioms shared_on_tables_of_unread

end FreshCut
end
end Alias29.U2752.LogCap.Price

import SignLogCapMomentReplayKeys2752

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

theorem zero_on_dead (t : Trace (D → BitVec 256)) (i : ℕ) (j : Level)
    (k : Kind) (v : ℝ) (no : ¬ ∃ g, t.live i g = some j) :
    part sheet15Flow t i j k ≤ weight t i j * v := by
  have off (g) : t.live i g ≠ some j := fun h => no ⟨g,h⟩
  simp [part,weight,off]

theorem skip_on_tables (i : ℕ) (j : Level)
    (done : images2752.Termination)
    (cover : footprint (liftM (sub.run .sign (sk,m)) : OracleComp World _) ⊆ D)
    (entry : ∀ g : D → BitVec 256,
      liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk))
        (keyedView mark0 (Top.root Top.scanFull sk)) i ((m, g) : Sample D) = some j →
      EntryGap sk (Top.root Top.scanFull sk) m tree0 mark0 g)
    (step : ∀ g : D → BitVec 256,
      liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk))
        (keyedView mark0 (Top.root Top.scanFull sk)) i ((m, g) : Sample D) = some j →
      StepGap sk (Top.root Top.scanFull sk) m tree0 mark0 g) :
    let t := onTables sk tree0 mark0 m
    part sheet15Flow t i j .skip ≤ weight t i j * sheet15Flow.skip j := by
  intro t
  by_cases h : ∃ g, t.live i g = some j
  case neg => exact zero_on_dead t i j _ _ h
  obtain ⟨q,valid⟩ := live_keys sk m tree0 mark0 i j done cover h
  let top := Top.root Top.scanFull sk
  let tree := keyedView tree0 top
  let mark := keyedView mark0 top
  refine skip_of_unread sheet15Flow t (kap sk top m tree0 mark0 i)
    (q i j) (b0C sk top m tree0 mark0 i)
    (markC sk top m tree0 mark0 i) (fsC sk top m tree0 mark0 i) (rate15 : ℝ)
    (le_of_lt blockRate_lt_rate15) (sheet15Flow_value_ge_one j)
    (live_class_update sk m tree0 mark0 i j entry step q valid)
    (cut_hlive i j) ?_ (cut_hconst i j) (sheet15Flow_skip_bound j)
  intro c g hc hl hk
  obtain ⟨hfee, hnext⟩ := installed_skip_step sk tree mark (x := (m,g)) (i := i) (j := j) hl hk
  refine ⟨?_, ?_, hnext⟩
  · rw [cut_hmark i j c g hc hl, cut_hfs i j c g hc hl]
    have hr : g (q i j c) = scanReply sub sk i ((m, g) : Sample D) := by
      unfold scanReply
      rw [← valid i j c g hc hl]
      exact (hashOf_mem (x := (m, g)) _).symm
    rw [hr]
    change physKind sub sk tree mark i ((m, g) : Sample D) = .skip
    change kindAt sub sk tree mark i ((m, g) : Sample D) = .skip at hk
    unfold kindAt at hk
    cases e : physKind sub sk tree mark i ((m, g) : Sample D) <;> rw [e] at hk <;> first | rfl | cases hk
  · rw [← cut_hb i j c g hc hl]
    exact hfee


#print axioms zero_on_dead
#print axioms skip_on_tables

end FreshCut
end
end Alias29.U2752.LogCap.Price

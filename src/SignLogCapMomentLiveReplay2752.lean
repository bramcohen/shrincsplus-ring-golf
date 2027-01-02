import SignLogCapMomentUnread2752
import SignLogCapMomentKeyRead2752
import SignLogCapMomentKeyTree2752
import SignLogCapMomentFresh2752
import SignLogCapMomentReplay2752

/-! Live cut assembly. See docs/reduction/LiveReplay2752.md. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (sub)
open Uniform2752.Digest (Mark acceptance)
open Uniform2752.SignSheet15 (rate15 blockRate_lt_rate15)
open Uniform2752.PhysSheet (mStrat)
open Classical Finset BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

variable {D : Finset Query} (sk : SecretKey) (m : Message)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark)
    (hD : ∀ (i : ℕ) (g : D → BitVec 256), scanQuery sub sk i ((m, g) : Sample D) ∈ D)
    (inner : ℕ → Level → Fin 3 → ℝ) (i : ℕ) (j : Level)

include hD in
theorem skip_at_live_cut
    (entry : ∀ g : D → BitVec 256,
      liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk))
        (keyedView mark0 (Top.root Top.scanFull sk)) i ((m, g) : Sample D) = some j →
      EntryGap sk (Top.root Top.scanFull sk) m tree0 mark0 g)
    (step : ∀ g : D → BitVec 256,
      liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk))
        (keyedView mark0 (Top.root Top.scanFull sk)) i ((m, g) : Sample D) = some j →
      StepGap sk (Top.root Top.scanFull sk) m tree0 mark0 g)
    :
    let top := Top.root Top.scanFull sk
    let tree := keyedView tree0 top
    let mark := keyedView mark0 top
    let t := msgTrace sub sk tree mark m inner
    (∀ g, t.live i g = some j → t.kind i g = .skip →
      t.fee (i + 1) g ≤ t.fee i g + 1 ∧
      (t.live (i + 1) g = none ∨ t.live (i + 1) g = some j)) →
    part sheet15Flow t i j .skip ≤ weight t i j * sheet15Flow.skip j := by
  intro top tree mark t stepSkip
  refine skip_of_unread sheet15Flow t (kap sk top m tree0 mark0 i)
    (q0C sk top m tree0 mark0 hD i) (b0C sk top m tree0 mark0 i)
    (markC sk top m tree0 mark0 i) (fsC sk top m tree0 mark0 i) (rate15 : ℝ)
    (le_of_lt blockRate_lt_rate15) (sheet15Flow_value_ge_one j)
    (cut_hinv (sk := sk) (m := m) (top := top) (hD := hD) (tree0 := tree0) (mark0 := mark0) i j
      (fun u hl => hunread_of_gaps (entry u hl) (step u hl) hl)
      (hkey_of_tree sk (Top.root_scanFull_tree sk) m i))
    (cut_hlive i j) ?_ (cut_hconst i j) (sheet15Flow_skip_bound j)
  intro c g hc hl hk
  obtain ⟨hfee, hnext⟩ := stepSkip g hl hk
  refine ⟨?_, ?_, hnext⟩
  · rw [cut_hmark i j c g hc hl, cut_hfs i j c g hc hl]
    have hr : g (q0C sk top m tree0 mark0 hD i c) = scanReply sub sk i ((m, g) : Sample D) := by
      unfold scanReply
      rw [← cut_hq (hD := hD) i j c g hc hl]
      exact (hashOf_mem (x := (m, g)) _).symm
    rw [hr]
    change physKind sub sk tree mark i ((m, g) : Sample D) = .skip
    change kindAt sub sk tree mark i ((m, g) : Sample D) = .skip at hk
    unfold kindAt at hk
    cases e : physKind sub sk tree mark i ((m, g) : Sample D) <;> rw [e] at hk <;> first | rfl | cases hk
  · rw [← cut_hb i j c g hc hl]
    exact hfee

theorem shared_at_live_cut
    (entry : ∀ g : D → BitVec 256,
      liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk))
        (keyedView mark0 (Top.root Top.scanFull sk)) i ((m, g) : Sample D) = some j →
      EntryGap sk (Top.root Top.scanFull sk) m tree0 mark0 g)
    (step : ∀ g : D → BitVec 256,
      liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk))
        (keyedView mark0 (Top.root Top.scanFull sk)) i ((m, g) : Sample D) = some j →
      StepGap sk (Top.root Top.scanFull sk) m tree0 mark0 g)
    (s_aff u_aff z_max z_bar : Fin 3 → ℝ)
    (hs0 : ∀ s, 0 ≤ s_aff s) (hu0 : ∀ s, 0 ≤ u_aff s)
    (hz : ∀ s, z_max s ≤ (6 / 5 : ℝ) * z_bar s)
    (hy : ∀ s, 0 ≤ s_aff s * z_max s + u_aff s)
    (hb : (rate15 : ℝ) * (acceptance : ℝ) * ((6 * (j.val : ℝ) / 5) *
      ∑ s : Fin 3, (mStrat s.val : ℝ) * (s_aff s * z_bar s + u_aff s) * sharedPrefixPrice s) ≤
      sheet15Flow.shared j) :
    let top := Top.root Top.scanFull sk
    let tree := keyedView tree0 top
    let mark := keyedView mark0 top
    let t := msgTrace sub sk tree mark m inner
    let τ := kap sk top m tree0 mark0 i
    let q := q0C sk top m tree0 mark0 hD i
    let b := b0C sk top m tree0 mark0 i
    let mc := markC sk top m tree0 mark0 i
    let fs := fsC sk top m tree0 mark0 i
    (∀ c (s : Fin 3), (∃ g, τ g = c ∧ t.live i g = some j) →
      (𝔼 g : D → BitVec 256, if τ g = c then
        (if t.live i g = some j ∧ t.kind i g = .shared ∧ stratAt sub sk tree mark i (m, g) = s
         then quote sheet15Flow t (i + 1) g else 0) else 0) ≤
      (blockRate BUDGET_SIGN ^ b c * (rate15 : ℝ) * sharedPrefixPrice s *
        (s_aff s * z_max s + u_aff s)) *
        (𝔼 g : D → BitVec 256, if τ g = c ∧
          ∃ w, Uniform2752.PhysSelect.kind (mc c) (fs c) (g (q c)) = .shared s.val w
          then (1 : ℝ) else 0)) →
    part sheet15Flow t i j .shared ≤ weight t i j * sheet15Flow.shared j := by
  intro top tree mark t τ q b mc fs price
  exact shared_of_unread sheet15Flow t τ q b mc fs
    (fun g => stratAt sub sk tree mark i (m, g)) (rate15 : ℝ)
    sharedPrefixPrice s_aff u_aff z_max z_bar
    ((zero_le_one.trans (blockRate_one _)).trans (le_of_lt blockRate_lt_rate15))
    sharedPrefixPrice_nonneg hs0 hu0 hz hy
    (cut_hinv (sk := sk) (m := m) (top := top) (hD := hD) (tree0 := tree0) (mark0 := mark0) i j
      (fun u hl => hunread_of_gaps (entry u hl) (step u hl) hl)
      (hkey_of_tree sk (Top.root_scanFull_tree sk) m i))
    (cut_hconst i j) (cut_hlive i j) price hb

#print axioms skip_at_live_cut
#print axioms shared_at_live_cut
end
end Alias29.U2752.LogCap.Price

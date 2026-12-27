import Uniform2752WalkGuardCheck
import Uniform2754ChainRadiusProofJointShiftLightSaved
import Uniform2754ChainRadiusProofJointShiftLightTop

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §4.3 of the note Uniform2754WorkerThreeWalkGuard, the replaced statement `Reuse.ready`
(`Uniform2754ChainRadiusProofJointShiftLightTop.lean`: `HasLight` of the binding for every width
`i` and step `j < 6`) is proved from the four cube links (`ready_of_links`). The mass stays below
`2^192` at every step (`mass_lt_all`), so each column of the joint source, the live weight plus
the old debt, fits (`column_lt`), and `fromSaved` gives `HasLight`. -/
namespace WarmCore.Intake.Light
open Finset Token

theorem mass_lt_all (s : Setup) (hq : s.q ≤ 28) (hu : s.u = 16 ∨ s.u = 32 ∨ s.u = 64)
    (hcube : ∀ j, j < 6 → ∀ k, k ≤ 28 → CubeAt (s.stage j) k)
    (seed : 16 * mass s 0 ≤ 15 * 2 ^ 192 + 16 * 2 ^ 80) (j : Nat) (hj : j < 6) :
    mass s j < 2 ^ 192 := by
  have h := mass_all s hq hu hcube seed j (by omega)
  have c : 16 * (j + 1) * 2 ^ 80 ≤ 16 * 7 * 2 ^ 80 := by
    apply Nat.mul_le_mul_right
    omega
  have d : 16 * 7 * 2 ^ 80 < 2 ^ 192 := by decide
  generalize (2 : Nat) ^ 80 = E at *
  generalize (2 : Nat) ^ 192 = D at *
  omega

theorem column_lt (s : Setup) (j k : Nat) (hk : k ≤ s.q) (hm : mass s j < 2 ^ 192) :
    gross (eligible (s.state j)) s.q k + s.old j k < 2 ^ 192 := by
  refine Nat.lt_of_le_of_lt ?_ hm
  unfold mass
  rw [acc_eq]
  exact Finset.single_le_sum (f := fun k => gross (eligible (s.state j)) s.q k + s.old j k)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))

#print axioms mass_lt_all
#print axioms column_lt
end WarmCore.Intake.Light

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 32000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk

namespace Reuse
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)

theorem ready_of_links (D : Books) (la : D.a = WarmCore.Cube16B1.data)
    (lb : D.b = WarmCore.Cube32B1.data) (lc : D.c = WarmCore.Cube64B1.data)
    (lm : D.m = WarmCore.Cube16B7.data) (H : Thresholds) (t : Fin 28) :
    _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.ready D H t := by
  intro i j
  have hu : Event.width i = 16 ∨ Event.width i = 32 ∨ Event.width i = 64 := by
    fin_cases i <;> simp [Event.width]
  have hq : t.val + 1 ≤ 28 := by omega
  set S := binding D (Event.width i) (t.val + 1) (H i t).1 (H i t).2 with hS
  have hu' : 1 ≤ S.u := by
    rw [hS]; simp only [binding]; rcases hu with h | h | h <;> omega
  have hcube : ∀ n, n < 6 → ∀ k, k ≤ 28 → WarmCore.Intake.Light.CubeAt (S.stage n) k := by
    intro n hn k hk
    rw [hS, LeanBridge.stage D _ _ _ _ n hn]
    exact curve_cube D la lb lc lm _ _ hu k hk
  have seed := WarmCore.Intake.Light.seed_bound S hu' hq
  have hSu : S.u = 16 ∨ S.u = 32 ∨ S.u = 64 := hu
  have hSq : S.q ≤ 28 := hq
  have hm := WarmCore.Intake.Light.mass_lt_all S hSq hSu hcube seed j.val j.isLt
  have tests := WarmCore.Intake.Light.tests_all S hSq hSu hcube seed
  have r : WarmCore.Intake.Light.Stream.Saved S j.val (S.state j.val) (S.old j.val) :=
    ⟨fun n hn => tests n (by have := j.isLt; omega), rfl, rfl⟩
  refine fromSaved (L := (List.range (S.q + 1)).map
      (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible (S.state j.val)) S.q)) r rfl ?_
  intro k
  have := WarmCore.Intake.Light.column_lt S j.val k.val (by omega) hm
  simpa [getElem!_pos, show k.val < S.q + 1 by omega] using this

#print axioms ready_of_links
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

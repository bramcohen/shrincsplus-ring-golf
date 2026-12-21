import Uniform2754IncompleteD1Midpoint
import Uniform2754IncompleteD1GroupedMarker
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

structure ThreeNodes (g : ℤ) (b : ℕ) (gap : ℤ) (c r : ℕ) (need : Bool)
    (z : ℕ → ℚ≥0) : Prop where
  four : rawNode g b gap c r need 4 ≤ z 4
  six : rawNode g b gap c r need 6 ≤ z 6
  eight : rawNode g b gap c r need 8 ≤ z 8
  middle : (z 6 : ℚ) * z 8 ≤ ((trim:ℚ)^r * z 7)^2

theorem ThreeNodes.chordBound {g : ℤ} {b : ℕ} {gap : ℤ} {c r : ℕ} {need : Bool}
    {z : ℕ → ℚ≥0} (h : ThreeNodes g b gap c r need z) :
    chord Terminal.grid r (fun e => nonnegPart (rawNode g b gap c r need e)) ≤
      chord Terminal.grid r z := by
  have pos : 0 < (trim:ℚ) := by norm_num [trim]
  have nn (e : ℕ) : 0 ≤ rawNode g b gap c r need e :=
    (bigReplay g b gap (fun i => (_root_.Uniform2754.GridCalc.forestPrice 8 e i.1 : ℚ))
      (fun i => bigPrice i.1 e) c (-1) 0 need r).nn
  have seven : rawNode g b gap c r need 7 ≤ z 7 := by
    apply le_of_mul_le_mul_left _ (pow_pos pos r)
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    exact (midNode g b gap c r need).trans
      ((mul_le_mul h.six h.eight (nn 8) (NNRat.coe_nonneg _)).trans h.middle)
  apply chord_mono _ Terminal.gridMono
  intro e he
  apply NNRat.coe_le_coe.mp
  change max _ 0 ≤ _
  rw [max_eq_left (nn e)]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl
  · exact h.four
  · exact h.six
  · exact seven
  · exact h.eight

#print axioms ThreeNodes.chordBound
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

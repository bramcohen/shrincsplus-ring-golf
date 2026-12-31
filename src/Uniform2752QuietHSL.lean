import Uniform2752QuietAllParams
import Uniform2752QuietKindList
namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths PhysicalRanks ChainCompact
open scoped Classical BigOperators NNRat
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
noncomputable section
theorem targetMass_eq_one_iff (c : Paired.ChainHistory.Kind) :
  Paired.ChainHistory.targetMass c = 1 ↔ c = Paired.ChainHistory.Kind.center := by
 cases c <;> simp [Paired.ChainHistory.targetMass]
theorem lift_one_iff (k : Fin 3) {q : ℕ} (w : WitnessV2 k q 11) (h : Fin q) :
  liftA k w h = 1 ↔
   Paired.ChainHistory.kind 11 (w.2.1 h).toStatus = Paired.ChainHistory.Kind.center :=
 targetMass_eq_one_iff _
theorem lift_side (k : Fin 3) {q : ℕ} (w : WitnessV2 k q 11) (h : Fin q) :
  6 * liftP k w h = PhysicalRanks.sideP (Paired.ChainHistory.kind 11 (w.2.1 h).toStatus) := by
 unfold liftP PhysicalRanks.sideP
 ring
theorem lift_hsl (k : Fin 3) {q : ℕ} (w : WitnessV2 k q 11) (h : Fin q) :
  (liftA k w h = 1 ∧ liftP k w h = 0) ∨
   (liftA k w h = 0 ∧ liftP k w h = 6 * liftP k w h / 6 ∧ 0 ≤ 6 * liftP k w h ∧
     6 * liftP k w h ≤ 1) := by
 unfold liftA liftP
 generalize Paired.ChainHistory.kind 11 (w.2.1 h).toStatus = c
 cases c <;> norm_num [Paired.ChainHistory.targetMass, Paired.ChainHistory.tightEdge]
#print axioms lift_hsl
end
end Uniform2754.ChainDetailed.Product

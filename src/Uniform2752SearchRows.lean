import Uniform2752Search
import Uniform2752BridgeStrict
import Uniform2752Bridge
namespace Uniform2752.CountScreen
open Uniform2753.CountScreen (missFraction missFraction_eq)
open Uniform2753.CountScreen.Rates
open Uniform2752.Bridge (strict)
open Finset
def stageCost (d : Bridge.Data) (i : ℕ) : ℚ :=
 Bridge.loss i + (1 - Bridge.chance d i) ^ d.O i + Bridge.reject d i ^ 14
theorem search_eq_stage {i c : ℕ} (hi : i < 4) (hc : c < newCT i) :
  let ok := selectedDraws (layer i) (newCT i) c
  loss i + missFraction (range (2^144)) ok (data i).offers +
   missFraction (allDraws (layer i) (newCT i) c) ok 14 = stageCost strict i := by
 obtain ⟨p, q⟩ := draw_rates hc (checked i hi) (checks i hi)
 have agree : ∀ l < 4, loss l = Bridge.loss l ∧
   Bridge.chance strict l = chance (data l).screened ∧
   Bridge.reject strict l = reject (data l).nx (data l).screened ∧
   strict.O l = (data l).offers := by decide +kernel
 obtain ⟨same, left, right, offers_eq⟩ := agree i hi
 dsimp only [newCT]
 rw [missFraction_eq, missFraction_eq, p, q, same, stageCost, left, right, offers_eq]
theorem strict_bound {i : ℕ} (hi : i < 4) :
  stageCost strict i ≤ ((data i).share / 10000 : ℚ) / 2 ^ bits i := by
 have hc : 0 < newCT i := (checks i hi).2.2.2.1
 exact (search_eq_stage hi hc).symm.trans_le (search_bound hi hc)
#print axioms search_eq_stage
#print axioms strict_bound
end Uniform2752.CountScreen

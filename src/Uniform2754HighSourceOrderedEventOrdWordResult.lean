import Uniform2754HighSourceOrderedEventOrdWordPlan
import Uniform2754HighSourceOrderedEventOrdWordValid
import Uniform2754HighSourceOrderedEventOrdWordEvidence

/-! The forest moment chain for an arbitrary oriented word and
any of the eight parameter rows. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open Finset RunChain ForestMass
noncomputable section
set_option maxHeartbeats 1600000

variable (large wide z : Bool)
local notation "P" => parameters large wide z

theorem rateOK : RatesOK (parameters large wide z).q (rowR (parameters large wide z).u (parameters large wide z).z) (Frow (ForestMass.weight P)) :=
  ratesOK_row _ _ _ (fun _ => rfl)
    (fun _ => mul_nonneg (Nat.cast_nonneg _) (rowR_nonneg _ _ _)) (positive large wide z)

variable (w : ℕ → Bool) (path : ℕ → Site)
  (hp : ∀ s, path (s+1) = step (path s) (w s)) (orient : w 9 = true)

def schedule := base w path P (rateOK large wide z)

include hp in
theorem normalizer :
    (schedule large wide z w path).normalizer 32 9 ≤ 1037172/1000000 :=
  base_normalizer w path hp P (rateOK large wide z)
    (rates large wide z) (valid large) (fun _ => rfl)

include hp orient

theorem slice (i : Fin 31) : (schedule large wide z w path).Step (i.val+10) :=
  base_step w path hp P (rateOK large wide z) (rates large wide z) (valid large)
    (fun _ => rfl) orient Date.WordRecur.ready i

theorem middle_mass (roots : ℕ → Slice) (N : ℕ) :
    ∑ Q ∈ middle roots N 36,
      (ForestMoment.extend (schedule large wide z w path)).mass (readDay Q) 36 9 ∅ ≤
      37173/1000000 :=
  middle_bound w path hp P (rateOK large wide z) (rates large wide z) (valid large)
    (fun _ => rfl) orient Date.WordRecur.ready roots N

#print axioms normalizer
#print axioms slice
#print axioms middle_mass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP

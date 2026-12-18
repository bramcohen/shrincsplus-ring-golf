import RootEarlyBind
namespace Short2755.Primary.RootGame.FitsCert
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset Distinct
open ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def pay (g : ℚ → ℚ) (t : Fin 3) (n : ℕ) : ℚ :=
  if 0 < n ∧ n ≤ 28 then umean (Fin n → Choice) (fun H => g (RootPrice.amount t H)) else 0

theorem payGood (g : ℚ → ℚ) (hg : ∀ v : ℚ, 0 ≤ v → 0 ≤ g v) (t : Fin 3) :
    Distinct.Good (pay g t) := by
  constructor
  · intro n
    unfold pay
    split
    · exact umean_nonneg (fun H => hg _ (umean_nonneg (RootPrice.nn _ H)))
    · exact le_rfl
  · intro n hn
    simp [pay,not_le.mpr hn]

def Aggregate {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]
    (L : Distinct.Layout J K) (μ : Law I) (r : Row) (x : J → I → ℚ) : Prop :=
  ∀ g : ℚ → ℚ, g 0 = 0 → μ.ev (fun i => ∑ j, g (x j i)) =
    L.ν.ev (Distinct.total (2^40+r.cap) (fun k j => Distinct.rate (L.mass k) (L.cls j))
      (Distinct.masked L.cls L.sets (pay g)))
#print axioms payGood
end
end Short2755.Primary.RootGame.FitsCert

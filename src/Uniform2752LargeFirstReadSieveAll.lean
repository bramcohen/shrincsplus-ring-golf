import Uniform2752LargeFirstReadSieveOmit

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

open Reentry.LargePort.Donor
open Uniform2752InteriorBandSieveUpperRef (upperRef)
namespace Column

variable {X : Type} [Fintype X] [DecidableEq X]

def eligible (first : ℕ) := (range 3).filter (min first 2 ≤ ·)

def fixedSplit (d : Menu) (xs : Finset Arc → List Arc) (r : ℕ) (K W : Finset X)
    (edge : Fin W.card → Fin 3 → Fin 33 → ℚ) (u : X → ℚ) :=
  ∑ S ∈ d.sets, largeSum d S edge *
    (purchase (xs S) r (K \ W).card * ∏ x ∈ K \ W, u x)

theorem all_splits (K : Finset X) (r first z : ℕ) (hz : z < 7)
    (d : ℕ → Menu) (xs : Finset Arc → List Arc)
    (listed : ∀ f ∈ eligible first, Listed (d f) r (7*f+z) xs)
    (edge : X → Fin 3 → Fin 33 → ℚ) (u : X → ℚ)
    (nn : ∀ j g x, 0 ≤ edge j g x) (un : ∀ x, 0 ≤ u x)
    (cap : ∀ j g, ∑ x, edge j g x ≤ units g * u j) :
    (∑ W ∈ K.powerset, ∑ f ∈ eligible first,
      fixedSplit (d f) xs r K W (fun j => edge (headOrder W j).val) u) ≤
      ((upperRef 29 r first false Q29.K).getD z 0 : ℚ) / SCALE *
        ∏ x ∈ K, 26 * u x := by
  refine subsets K r first z hz _ u un ?_
  intro W sub
  have eq : allowance r first z K.card W.card =
      ∑ f ∈ eligible first, if W.card < 30 then
        (columnPrices r (7*f+z) (min 7 K.card) W.card).bill else 0 := by
    by_cases yes : W.card < 30 <;> simp [allowance,eligible,yes]
  rw [eq,mul_sum,sum_mul]
  exact sum_le_sum fun f hf => (listed f hf).capped K W sub
    (fun j => edge (headOrder W j).val) u (fun _ => nn _) un (fun _ => cap _)

#print axioms all_splits
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref

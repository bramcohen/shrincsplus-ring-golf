import Uniform2752LargeFirstReadRouteBound
import Uniform2752LargeFirstReadRouteAge
import Uniform2752LargeFirstReadTagSum
import Uniform2752LargeFirstReadHeadActive
import Uniform2752InteriorBandSmallColumn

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

open Reentry.LargePort.Donor Reentry.LargePort.FirstCover.Tariff
open Uniform2752InteriorBandSieveUpperRef (upperRef)
namespace Column

variable {X : Type} [Fintype X] [DecidableEq X] {q r : ℕ}
local notation "Y" => Bundle (firstPlan q r)

theorem initial_nn (q : ℕ) (xs : List Arc) : 0 ≤ initial q xs r := by
  refine mul_nonneg (by positivity) ?_
  exact prod_nonneg fun x _ => zero_le_one.trans (Direct.surcharge_ge x)

theorem signed_bound (k : Fin 3) (lo : 29 ≤ q) (hiq : q ≤ 45)
    (D : Finset (List Arc)) (j z : ℕ) (hz : z < 7)
    (en : ∀ xs ∈ D, Enumerated xs) (skip : ∀ xs ∈ D, xs ∉ triples)
    (live : ∀ xs ∈ D, xs.length + (firstPlan q r).len xs ≤ q)
    (start : ∀ xs ∈ D, ∀ x ∈ xs, 7-k.val ≤ j+1+x.1.val)
    (tag : ∀ xs ∈ D, nearTag xs = z)
    (F : ∀ xs, Finset (Fin ((firstPlan q r).len xs) → Small.Marker))
    (cost : Y → ℚ) (A B : Y → Finset X) (e : X → X → ℚ)
    (edge : X → Fin 3 → Fin 33 → ℚ) (sm : X → Small.Marker → ℚ) (u : X → ℚ)
    (nn : ∀ x y, 0 ≤ e x y)
    (eg : ∀ j g x, 0 ≤ edge j g x) (sn : ∀ j x, 0 ≤ sm j x)
    (un : ∀ j, 0 ≤ u j) (cap : ∀ j g, ∑ x, edge j g x ≤ units g * u j)
    (named : ∀ j g, ∑ x, sm j (g,x) ≤ Small.factor g * u j)
    (price : ∀ y ∈ D.sigma F, 0 ≤ cost y ∧ cost y ≤ initial q y.1 r *
      listFee (gaps y.1.toFinset) (requiredCells q y.1) y.2)
    (large : ∀ y ∈ D.sigma F, ∃ src : Fin ((routeMenu D).count y.1.toFinset) → X,
      A y ⊆ univ.image src ∧ ∀ j x, e (src x) j ≤
        edge j (age ((routeMenu D).arc y.1.toFinset x)) ((routeMenu D).arc y.1.toFinset x).2)
    (small : ∀ y ∈ D.sigma F, ∃ src : Fin ((firstPlan q r).len y.1) → X,
      B y ⊆ univ.image src ∧ ∀ j x, e (src x) j ≤ sm j (y.2 x))
    (K : Finset X) :
    (∑ y ∈ D.sigma F, cost y * assignCost e K (A y ∪ B y)) ≤
      ((upperRef q r (6-k.val-j) false (FirstBooks.K q)).getD z 0 : ℚ) / SCALE * ∏ x ∈ K, 26 * u x := by
  rw [Finset.sum_sigma]
  exact route_bound q lo hiq D r (6-k.val-j) z hz en skip live
    (fun xs hx => eligible_age hz (tag xs hx) (start xs hx))
    (fun xs hx => (first_age hz (tag xs hx)).2)
    F (fun xs p => cost ⟨xs,p⟩) (fun xs p => A ⟨xs,p⟩) (fun xs p => B ⟨xs,p⟩)
    (fun xs => Small.weight (gaps xs.toFinset)) e edge sm u nn
    (fun _ => Small.weight_nonneg _) eg sn un cap (fun _ _ => initial_nn q _)
    (fun _ _ => Small.weight_sum _)
    (fun _ _ v => Small.column _ (sm v) (sn v) (u v) (un v) (named v))
    (fun xs hx p hp => price ⟨xs,p⟩ (mem_sigma.mpr ⟨hx,hp⟩))
    (fun xs hx p hp => large ⟨xs,p⟩ (mem_sigma.mpr ⟨hx,hp⟩))
    (fun xs hx p hp => small ⟨xs,p⟩ (mem_sigma.mpr ⟨hx,hp⟩)) K

#print axioms signed_bound
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref

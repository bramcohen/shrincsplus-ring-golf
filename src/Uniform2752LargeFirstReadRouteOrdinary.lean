import Uniform2752LargeFirstReadRouteSigned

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

theorem ordinary_heads (k : Fin 3) (lo : 29 ≤ q) (hiq : q ≤ 45)
    (D : Finset (List Arc)) (j z : ℕ) (hz : z < 7)
    (en : ∀ xs ∈ D, Enumerated xs) (skip : ∀ xs ∈ D, xs ∉ triples)
    (live : ∀ xs ∈ D, xs.length + (firstPlan q r).len xs ≤ q)
    (start : ∀ xs ∈ D, ∀ x ∈ xs, 7-k.val ≤ j+1+x.1.val)
    (tag : ∀ xs ∈ D, nearTag xs = z)
    (F : ∀ xs, Finset (Fin ((firstPlan q r).len xs) → Small.Marker))
    (U : Finset Y) (le : D.sigma F ⊆ U)
    (site A B T : Y → Finset X) (fee : Y → ℚ) (p d : X → ℚ)
    (H : ℚ) (e : X → X → ℚ)
    (edge : X → Fin 3 → Fin 33 → ℚ) (sm : X → Small.Marker → ℚ) (u : X → ℚ)
    (nn : ∀ x y, 0 ≤ e x y)
    (eg : ∀ j g x, 0 ≤ edge j g x) (sn : ∀ j x, 0 ≤ sm j x)
    (un : ∀ j, 0 ≤ u j) (cap : ∀ j g, ∑ x, edge j g x ≤ units g * u j)
    (named : ∀ j g, ∑ x, sm j (g,x) ≤ Small.factor g * u j)
    (nd : ∀ x, 0 ≤ d x)
    (off : ∀ y ∈ U, y ∉ D.sigma F → fee y = 0)
    (cost : ∀ y ∈ D.sigma F, 0 ≤ fee y * plain p (site y))
    (cover : ∀ y ∈ D.sigma F, site y ⊆ (A y ∪ B y) ∪ T y)
    (direct : ∀ y ∈ D.sigma F, ∀ S, assignCost e S (T y) ≤
      Family.premium y.1.toFinset * ∏ x ∈ S, d x)
    (price : ∀ y ∈ D.sigma F, fee y * plain p (site y) * Family.premium y.1.toFinset ≤ initial q y.1 r *
      listFee (gaps y.1.toFinset) (requiredCells q y.1) y.2)
    (large : ∀ y ∈ D.sigma F, ∃ src : Fin ((routeMenu D).count y.1.toFinset) → X,
      A y ⊆ univ.image src ∧ ∀ j x, e (src x) j ≤
        edge j (age ((routeMenu D).arc y.1.toFinset x)) ((routeMenu D).arc y.1.toFinset x).2)
    (small : ∀ y ∈ D.sigma F, ∃ src : Fin ((firstPlan q r).len y.1) → X,
      B y ⊆ univ.image src ∧ ∀ j x, e (src x) j ≤ sm j (y.2 x))
    (front : ((upperRef q r (6-k.val-j) false (FirstBooks.K q)).getD z 0 : ℚ) / SCALE ≤ H) :
    namedHeads U site fee p e H (fun x => 26 * u x + d x) := by
  refine named_active U (D.sigma F) le site (fun y => A y ∪ B y) T fee p e
    (fun y => Family.premium y.1.toFinset) H (fun x => 26 * u x) d
    nn nd off cost cover direct ?_
  intro W
  refine le_trans ?_ (mul_le_mul_of_nonneg_right front (prod_nonneg fun x _ =>
    mul_nonneg (by norm_num) (un x)))
  refine signed_bound k lo hiq D j z hz en skip live start tag F
    (fun y => fee y * plain p (site y) * Family.premium y.1.toFinset)
    A B e edge sm u nn eg sn un cap named ?_ large small W
  exact fun y hy => ⟨mul_nonneg (cost y hy)
    (show 0 ≤ Family.premium y.1.toFinset from by
      unfold Family.premium
      exact prod_nonneg fun x _ => zero_le_one.trans (Direct.surcharge_ge x)),price y hy⟩

#print axioms ordinary_heads
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref

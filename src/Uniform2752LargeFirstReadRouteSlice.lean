import Uniform2752LargeFirstReadRouteColumns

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
namespace Column

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]

/-- The two injections have separate domains after fixing the names of
the large heads. The large-coordinate envelope is shared by all lists. -/
theorem route_slice (q : ℕ) (D : Finset (List Arc)) (xs : List Arc) (r : ℕ)
    (w : Y → ℚ) (W V : Finset X)
    (F : Finset (Fin ((firstPlan q r).len xs) → Y))
    (cost : (Fin ((firstPlan q r).len xs) → Y) → ℚ)
    (A B : (Fin ((firstPlan q r).len xs) → Y) → Finset X)
    (e : X → X → ℚ) (edge : X → Fin 3 → Fin 33 → ℚ) (sm : X → Y → ℚ)
    (u : X → ℚ)
    (nn : ∀ x y, 0 ≤ e x y) (w0 : ∀ x, 0 ≤ w x)
    (en : ∀ j g x, 0 ≤ edge j g x) (sn : ∀ j x, 0 ≤ sm j x)
    (init : 0 ≤ initial q xs r)
    (free : ∑ x, w x ≤ 3 * (gaps xs.toFinset).card)
    (named : ∀ j, ∑ x, w x * sm j x ≤ 3*1024 * u j)
    (price : ∀ p ∈ F, 0 ≤ cost p ∧ cost p ≤ initial q xs r *
      ∏ a, w (p a) / ((requiredCells q xs-8*a.val : ℕ) : ℚ))
    (large : ∀ p ∈ F, ∃ src : Fin ((routeMenu D).count xs.toFinset) → X,
      A p ⊆ univ.image src ∧ ∀ j x, e (src x) j ≤
        edge j (age ((routeMenu D).arc xs.toFinset x)) ((routeMenu D).arc xs.toFinset x).2)
    (small : ∀ p ∈ F, ∃ src : Fin ((firstPlan q r).len xs) → X,
      B p ⊆ univ.image src ∧ ∀ j x, e (src x) j ≤ sm j (p x)) :
    ∑ p ∈ F, cost p * (assignCost e W (A p) * assignCost e V (B p)) ≤
      largeSum (routeMenu D) xs.toFinset (fun j => edge (headOrder W j).val) *
        (purchase q xs r V.card * ∏ x ∈ V, u x) := by
  let a := fun j : Fin W.card => fun x => edge (headOrder W j).val
    (age ((routeMenu D).arc xs.toFinset x)) ((routeMenu D).arc xs.toFinset x).2
  let b := fun p : Fin ((firstPlan q r).len xs) → Y =>
    fun j : Fin V.card => fun x => sm (headOrder V j).val (p x)
  have each (p) (hp : p ∈ F) : cost p * (assignCost e W (A p) * assignCost e V (B p)) ≤
      largeSum (routeMenu D) xs.toFinset (fun j => edge (headOrder W j).val) *
      (initial q xs r * (∏ x, w (p x) / ((requiredCells q xs-8*x.val : ℕ) : ℚ)) *
        ∑ g : Fin V.card ↪ Fin ((firstPlan q r).len xs), ∏ j, b p j (g j)) := by
    obtain ⟨l,lc,lh⟩ := large p hp
    obtain ⟨s,sc,sh⟩ := small p hp
    have h := embed_bound e nn W _ l a lc (fun _ => lh _)
    have k := embed_bound e nn V _ s (b p) sc (fun _ => sh _)
    have c := price p hp
    refine (mul_le_mul c.2 (mul_le_mul h k (assign_nonneg e nn _ _)
      ((assign_nonneg e nn _ _).trans h))
      (mul_nonneg (assign_nonneg e nn _ _) (assign_nonneg e nn _ _)) (c.1.trans c.2)).trans ?_
    unfold largeSum a
    exact le_of_eq (by ring)
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (small_group q xs r w F V
    (fun j => sm (headOrder V j).val) u w0 (fun _ => sn _) free (fun _ => named _) init)
    (sum_nonneg fun g _ => prod_nonneg fun _ _ => en _ _ _)

#print axioms route_slice
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref

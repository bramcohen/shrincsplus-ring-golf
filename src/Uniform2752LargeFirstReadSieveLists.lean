import Uniform2752LargeFirstReadHeadLists
import Uniform2752LargeFirstReadSievePurchase
import Uniform2752LargeFirstReadSieveSmall
import Uniform2752LargeFirstReadSieveSelected

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

open Reentry.LargePort.Donor
namespace Column

set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]

def initial (q : ℕ) (xs : List Arc) (r : ℕ) : ℚ :=
  let n := xs.length + (firstPlan q r).len xs
  (Small.fallNat r n : ℚ) / 2048^n * Family.premium xs.toFinset

theorem small_group (q : ℕ) (xs : List Arc) (r : ℕ) (w : Y → ℚ)
    (F : Finset (Fin ((firstPlan q r).len xs) → Y)) (V : Finset X)
    (edge : Fin V.card → Y → ℚ) (u : X → ℚ)
    (w0 : ∀ x, 0 ≤ w x) (e0 : ∀ i x, 0 ≤ edge i x)
    (freeCap : ∑ x, w x ≤ 3 * (gaps xs.toFinset).card)
    (namedCap : ∀ i, ∑ x, w x * edge i x ≤ (3 * 1024) * u (headOrder V i).val)
    (nn : 0 ≤ initial q xs r) :
    (∑ p ∈ F, initial q xs r * (∏ a, w (p a) / ((requiredCells q xs-8*a.val : ℕ) : ℚ)) *
      (∑ g : Fin V.card ↪ Fin ((firstPlan q r).len xs), ∏ j, edge j (p (g j)))) ≤
        purchase q xs r V.card * ∏ x ∈ V, u x := by
  rw [← heads_prod u V]
  exact small_weighted w edge w0 e0 F (gaps xs.toFinset).card
    (fun j => u (headOrder V j).val) freeCap namedCap _ nn _
end

variable {X : Type} [Fintype X] [DecidableEq X]
variable {q : ℕ} {d : Menu} {r col : ℕ} {xs : Finset Arc → List Arc}

def largeSum (d : Menu) (S : Finset Arc) {i : ℕ}
    (edge : Fin i → Fin 3 → Fin 33 → ℚ) :=
  ∑ g : Fin i ↪ Fin (d.count S), ∏ j, edge j (age (d.arc S (g j))) (d.arc S (g j)).2

theorem Listed.lists (lo : 29 ≤ q) (hiq : q ≤ 45) (a : Listed q d r col xs)
    (K W : Finset X) (sub : W ⊆ K)
    (edge : Fin W.card → Fin 3 → Fin 33 → ℚ) (u : X → ℚ)
    (nn : ∀ j g x, 0 ≤ edge j g x) (un : ∀ x, 0 ≤ u x)
    (cap : ∀ j g, ∑ x, edge j g x ≤ units g * u (headOrder W j).val) :
    (K.card.choose W.card : ℚ) *
      (∑ S ∈ d.sets, largeSum d S edge *
        (purchase q (xs S) r (K \ W).card * ∏ x ∈ K \ W, u x)) ≤
      (columnPrices q r col (min 7 K.card) W.card).bill * ∏ x ∈ K, 26 * u x := by
  have result := a.selected lo hiq (K \ W).card edge (fun j => u (headOrder W j).val)
    nn (fun _ => un _) cap
  have count : W.card + (K \ W).card = K.card := by
    rw [card_sdiff_of_subset sub]
    exact Nat.add_sub_of_le (card_le_card sub)
  rw [count,heads_prod u W,d.expand] at result
  have bound := mul_le_mul_of_nonneg_right result
    (prod_nonneg (s := K \ W) fun x _ => un x)
  rw [prod_mul_distrib,prod_const,← prod_sdiff sub (f := u)]
  refine le_trans (le_of_eq ?_) (bound.trans (le_of_eq (by ring)))
  rw [mul_assoc _ (∑ _ ∈ _, _) _,sum_mul]
  apply congrArg
  refine sum_congr rfl fun S _ => ?_
  rw [largeSum,sum_mul,sum_mul]
  exact sum_congr rfl fun g _ => (mul_assoc ..).symm

end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref

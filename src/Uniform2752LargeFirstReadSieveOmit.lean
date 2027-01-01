import Uniform2752LargeFirstReadSieveLists
import Uniform2752LargeFirstReadSieveChoose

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

variable {X : Type} [Fintype X] [DecidableEq X]
variable {q : ℕ} {d : Menu} {r col i : ℕ} {xs : Finset Arc → List Arc}

theorem Listed.empty (a : Listed q d r col xs) (S : Finset Arc) (hs : S ∈ d.sets)
    (hi : 1 + min q 33 ≤ i) (edge : Fin i → Fin 3 → Fin 33 → ℚ) :
    largeSum d S edge = 0 := by
  have size : d.count S ≤ S.card := by
    have le := card_le_card (show univ.image (d.arc S) ⊆ S from
      image_subset_iff.mpr fun j _ => d.member S hs j)
    simpa [card_image_of_injective _ (d.inj S hs)] using le
  refine sum_eq_zero fun g _ => ?_
  have le : i ≤ d.count S := by simpa using Fintype.card_le_of_embedding g
  have upper := a.valid.size S hs
  omega

theorem Listed.capped (lo : 29 ≤ q) (hiq : q ≤ 45) (a : Listed q d r col xs)
    (K W : Finset X) (sub : W ⊆ K)
    (edge : Fin W.card → Fin 3 → Fin 33 → ℚ) (u : X → ℚ)
    (nn : ∀ j g x, 0 ≤ edge j g x) (un : ∀ x, 0 ≤ u x)
    (cap : ∀ j g, ∑ x, edge j g x ≤ units g * u (headOrder W j).val) :
    (K.card.choose W.card : ℚ) *
      (∑ S ∈ d.sets, largeSum d S edge *
        (purchase q (xs S) r (K \ W).card * ∏ x ∈ K \ W, u x)) ≤
      (if W.card < 1 + min q 33 then (columnPrices q r col (min 7 K.card) W.card).bill else 0) *
        ∏ x ∈ K, 26 * u x := by
  split
  · exact a.lists lo hiq K W sub edge u nn un cap
  next out =>
    rw [sum_eq_zero (fun S hs => mul_eq_zero_of_left (a.empty S hs (not_lt.mp out) edge) _),
      mul_zero,zero_mul]

#print axioms Listed.capped
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref

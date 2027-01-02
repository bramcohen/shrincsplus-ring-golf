import Uniform2752LargeFirstReadSievePurchase
import Uniform2752InteriorBandSmallSum
import Uniform2752LargeFirstReadSieveSplit
import Uniform2752LargeFirstReadHeadLists
import Uniform2752LargeFirstReadSieveFront
import Uniform2752LargeFirstReadRouteOrder
import Uniform2752InteriorBandTriples
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

namespace Column

theorem small_weighted {X : Type} [Fintype X] {k z : ℕ}
    (w : X → ℚ) (edge : Fin z → X → ℚ)
    (w0 : ∀ x, 0 ≤ w x) (e0 : ∀ i x, 0 ≤ edge i x)
    (F : Finset (Fin k → X)) (R : ℚ) (u : Fin z → ℚ)
    (freeCap : ∑ x, w x ≤ 3 * R)
    (namedCap : ∀ i, ∑ x, w x * edge i x ≤ (3 * 1024) * u i)
    (price : ℚ) (nn : 0 ≤ price) (c : ℕ) :
    (∑ p ∈ F, price * (∏ a, w (p a) / ((c-8*a.val : ℕ) : ℚ)) *
      (∑ e : Fin z ↪ Fin k, ∏ j, edge j (p (e j)))) ≤
    price / ↑(∏ j ∈ range k, (c-8*j)) *
      (k.descFactorial z * ((3*R)^(k-z) * (3*1024)^z)) * ∏ j, u j := by
  have bound := Small.small_bound w edge w0 e0 F R u freeCap namedCap
  let D : ℚ := ↑(∏ j ∈ range k, (c-8*j))
  have eq : (∏ a : Fin k, ((c-8*a.val : ℕ) : ℚ)) = D := by
    unfold D
    rw [Nat.cast_prod]
    exact (Fin.prod_univ_eq_prod_range (fun a => ((c-8*a : ℕ) : ℚ)) k)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left bound
    (div_nonneg nn (show 0 ≤ D from Nat.cast_nonneg _))).trans (le_of_eq (by unfold D; ring)))
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [prod_div_distrib,eq,mul_sum,mul_sum]
  exact le_of_eq (sum_congr rfl fun e _ => by unfold Small.cost; ring)

end Column
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

namespace Column

variable {q : ℕ} {d : Menu} {r col i : ℕ} {xs : Finset Arc → List Arc}

theorem Listed.selected (lo : 29 ≤ q) (hiq : q ≤ 45) (a : Listed q d r col xs) (z : ℕ)
    (edge : Fin i → Fin 3 → Fin 33 → ℚ) (u : Fin i → ℚ)
    (nn : ∀ j g x, 0 ≤ edge j g x) (un : ∀ j, 0 ≤ u j)
    (cap : ∀ j g, ∑ x, edge j g x ≤ units g * u j) :
    (Nat.choose (i+z) i : ℚ) *
      (∑ p ∈ d.picks i, (∏ j, edge j (age (p.2 j)) (p.2 j).2) * purchase q (xs p.1) r z) ≤
      (columnPrices q r col (min 7 (i+z)) i).bill * 26^(i+z) * ∏ j, u j := by
  have h := by_age q d r col (min 7 (i+z)) a.valid
    (fun S => (Nat.choose (i+z) i : ℚ) * purchase q (xs S) r z / 26^(i+z))
    (a.paid lo hiq z) edge u nn un cap
  rw [mul_right_comm _ ((26:ℚ)^(i+z))]
  apply (div_le_iff₀ (by positivity : (0:ℚ) < 26^(i+z))).mp
  refine le_trans (le_of_eq ?_) h
  rw [mul_sum,sum_div]
  exact sum_congr rfl fun p _ => by ring

end Column
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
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

end Column
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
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
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

open Uniform2752InteriorBandSieveUpperRef (upperRef)
namespace Column

theorem bill_nn (q r col h i : ℕ) : 0 ≤ (columnPrices q r col h i).bill := by
  let b := columnPrices q r col h i
  unfold Prices.bill
  refine add_nonneg (sum_nonneg fun k hk =>
    mul_nonneg (Nat.cast_nonneg _) (b.short_nn k hk)) ?_
  exact sum_nonneg fun k hk => sum_nonneg fun l _ =>
    mul_nonneg (by positivity) (b.long_nn k hk l)

def allowance (q r first z n i : ℕ) : ℚ :=
  if i < 1 + min q 33 then ∑ f ∈ (range 3).filter (min first 2 ≤ ·),
    (columnPrices q r (7*f+z) (min 7 n) i).bill else 0

theorem allowance_sum (q r first z n : ℕ) (lo : 29 ≤ q) (hz : z < 7) :
    ∑ i ∈ range (n+1), allowance q r first z n i ≤
      ((upperRef q r first false (FirstBooks.K q)).getD z 0 : ℚ) / SCALE := by
  refine le_trans ?_ (front q r first z _ lo hz (min_le_left 7 n))
  rw [sum_comm (s := (range 3).filter (min first 2 ≤ ·))]
  unfold allowance
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => sum_nonneg fun f _ => bill_nn q _ _ _ _)
  exact fun i hi => mem_range.mpr (mem_filter.mp hi).2

theorem subsets {X : Type} (K : Finset X) (q r first z : ℕ) (lo : 29 ≤ q) (hz : z < 7)
    (charge : Finset X → ℚ) (u : X → ℚ) (nn : ∀ x, 0 ≤ u x)
    (bound : ∀ W ⊆ K, (K.card.choose W.card : ℚ) * charge W ≤
      allowance q r first z K.card W.card * (∏ x ∈ K, 26 * u x)) :
    ∑ W ∈ K.powerset, charge W ≤
      ((upperRef q r first false (FirstBooks.K q)).getD z 0 : ℚ) / SCALE * ∏ x ∈ K, 26 * u x := by
  let g := fun i => allowance q r first z K.card i * (∏ x ∈ K, 26 * u x) /
    (K.card.choose i : ℚ)
  have each (W : Finset X) (h : W ∈ K.powerset) : charge W ≤ g W.card := by
    have sub := mem_powerset.mp h
    have p : (0:ℚ) < K.card.choose W.card := by exact_mod_cast Nat.choose_pos (card_le_card sub)
    exact (le_div_iff₀ p).mpr ((mul_comm ..).le.trans (bound W sub))
  refine (sum_le_sum each).trans ?_
  rw [sum_powerset_apply_card]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (allowance_sum q r first z K.card lo hz)
    (prod_nonneg fun x _ => mul_nonneg (by norm_num) (nn x)))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  have p : (0:ℚ) < K.card.choose i := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [nsmul_eq_mul]
  unfold g
  exact le_of_eq (by field_simp)

end Column
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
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

end Column
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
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

def fixedSplit (q : ℕ) (d : Menu) (xs : Finset Arc → List Arc) (r : ℕ) (K W : Finset X)
    (edge : Fin W.card → Fin 3 → Fin 33 → ℚ) (u : X → ℚ) :=
  ∑ S ∈ d.sets, largeSum d S edge *
    (purchase q (xs S) r (K \ W).card * ∏ x ∈ K \ W, u x)

theorem all_splits (K : Finset X) (q r first z : ℕ) (lo : 29 ≤ q) (hiq : q ≤ 45) (hz : z < 7)
    (d : ℕ → Menu) (xs : Finset Arc → List Arc)
    (listed : ∀ f ∈ eligible first, Listed q (d f) r (7*f+z) xs)
    (edge : X → Fin 3 → Fin 33 → ℚ) (u : X → ℚ)
    (nn : ∀ j g x, 0 ≤ edge j g x) (un : ∀ x, 0 ≤ u x)
    (cap : ∀ j g, ∑ x, edge j g x ≤ units g * u j) :
    (∑ W ∈ K.powerset, ∑ f ∈ eligible first,
      fixedSplit q (d f) xs r K W (fun j => edge (headOrder W j).val) u) ≤
      ((upperRef q r first false (FirstBooks.K q)).getD z 0 : ℚ) / SCALE *
        ∏ x ∈ K, 26 * u x := by
  refine subsets K q r first z lo hz _ u un ?_
  intro W sub
  have eq : allowance q r first z K.card W.card =
      ∑ f ∈ eligible first, if W.card < 1 + min q 33 then
        (columnPrices q r (7*f+z) (min 7 K.card) W.card).bill else 0 := by
    by_cases yes : W.card < 1 + min q 33 <;> simp [allowance,eligible,yes]
  rw [eq,mul_sum,sum_mul]
  exact sum_le_sum fun f hf => (listed f hf).capped lo hiq K W sub
    (fun j => edge (headOrder W j).val) u (fun _ => nn _) un (fun _ => cap _)

end Column
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

namespace Column

def innerSites (S : Finset Arc) := S.filter interior

def routeMenu (D : Finset (List Arc)) : Menu where
  sets := D.image List.toFinset
  count S := (innerSites S).card
  arc S j := (Reentry.LargePort.Donor.headOrder (innerSites S) j).val
  inj S _ := Subtype.val_injective.comp (Reentry.LargePort.Donor.headOrder (innerSites S)).injective
  member S _ j := (mem_filter.mp (Reentry.LargePort.Donor.headOrder (innerSites S) j).property).1
  inside S _ j := (mem_filter.mp (Reentry.LargePort.Donor.headOrder (innerSites S) j).property).2

theorem enumerated_valid {xs : List Arc} (en : Enumerated xs) : Profile.Valid xs.toFinset :=
  ⟨en.minimal,fun _ h => en.valid _ (List.mem_toFinset.mp h),en.zero⟩

theorem skip_triples {xs : List Arc} (en : Enumerated xs) (skip : xs ∉ triples) :
    ¬ (xs.toFinset.card = 3 ∧ (missing xs.toFinset).card = 0) := by
  rintro ⟨size,zero⟩
  apply skip
  rw [List.toFinset_card_of_nodup en.distinct] at size
  refine (triple_iff en).mpr ⟨size,fun n hn => ?_⟩
  by_contra miss
  have mem : n ∈ missing xs.toFinset := mem_sdiff.mpr ⟨hn,miss⟩
  rw [card_eq_zero.mp zero] at mem
  exact notMem_empty _ mem

theorem route_listed {q : ℕ} {D : Finset (List Arc)} {r col : ℕ}
    (en : ∀ xs ∈ D, Enumerated xs)
    (skip : ∀ xs ∈ D, xs ∉ triples)
    (live : ∀ xs ∈ D, xs.length + (firstPlan q r).len xs ≤ q)
    (column : ∀ xs ∈ D, Profile.col xs.toFinset = col) :
    Listed q (routeMenu D) r col ordered := by
  have get (S : Finset Arc) (hs : S ∈ (routeMenu D).sets) : ordered S ∈ D := by
    obtain ⟨xs,hx,rfl⟩ := mem_image.mp hs
    rwa [(en _ hx).canonical]
  refine ⟨⟨?_,?_,?_⟩,fun _ _ => ordered_set _,fun S hs => (en _ (get _ hs)).distinct,
    fun S hs => live _ (get _ hs),?_⟩
  · intro S hs
    obtain ⟨xs,hx,rfl⟩ := mem_image.mp hs
    exact enumerated_valid (en _ hx)
  · intro S hs
    obtain ⟨xs,hx,rfl⟩ := mem_image.mp hs
    refine le_min ?_ (valid_card_le_33 (enumerated_valid (en _ hx)))
    rw [List.toFinset_card_of_nodup (en _ hx).distinct]
    exact (Nat.le_add_right _ _).trans (live _ hx)
  · intro S hs
    obtain ⟨xs,hx,rfl⟩ := mem_image.mp hs
    exact skip_triples (en _ hx) (skip _ hx)
  intro S hs
  obtain ⟨xs,hx,rfl⟩ := mem_image.mp hs
  exact column _ hx

end Column
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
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

def firstIndex (xs : List Arc) := Profile.col xs.toFinset / 7

def forAge (D : Finset (List Arc)) (f : ℕ) :=
  D.filter fun xs => firstIndex xs = f

variable {X : Type} [Fintype X] [DecidableEq X]

theorem route_fiber (q : ℕ) (D : Finset (List Arc)) (en : ∀ xs ∈ D, Enumerated xs)
    (r first : ℕ) (ageOk : ∀ xs ∈ D, firstIndex xs ∈ eligible first)
    (K W : Finset X) (edge : X → Fin 3 → Fin 33 → ℚ) (u : X → ℚ) :
    (∑ xs ∈ D, largeSum (routeMenu D) xs.toFinset (fun j => edge (headOrder W j).val) *
      (purchase q xs r (K \ W).card * ∏ x ∈ K \ W, u x)) =
      ∑ f ∈ eligible first, fixedSplit q (routeMenu (forAge D f)) ordered r K W
        (fun j => edge (headOrder W j).val) u := by
  rw [← sum_fiberwise_of_maps_to ageOk]
  refine sum_congr rfl fun f _ => ?_
  have inj : Set.InjOn List.toFinset (↑(forAge D f) : Set (List Arc)) := by
    intro xs hx ys hy eq
    exact (en xs (mem_filter.mp hx).1).canonical.symm.trans
      ((congrArg ordered eq).trans (en ys (mem_filter.mp hy).1).canonical)
  unfold fixedSplit
  rw [show (routeMenu (forAge D f)).sets = (forAge D f).image List.toFinset from rfl,
    sum_image inj]
  refine sum_congr rfl fun xs hx => ?_
  rw [(en xs (mem_filter.mp hx).1).canonical]
  rfl

theorem route_total (q : ℕ) (lo : 29 ≤ q) (hiq : q ≤ 45)
    (D : Finset (List Arc)) (r first z : ℕ) (hz : z < 7)
    (en : ∀ xs ∈ D, Enumerated xs)
    (skip : ∀ xs ∈ D, xs ∉ triples)
    (live : ∀ xs ∈ D, xs.length + (firstPlan q r).len xs ≤ q)
    (ageOk : ∀ xs ∈ D, firstIndex xs ∈ eligible first)
    (tag : ∀ xs ∈ D, Profile.col xs.toFinset = 7 * firstIndex xs + z)
    (K : Finset X) (edge : X → Fin 3 → Fin 33 → ℚ) (u : X → ℚ)
    (nn : ∀ j g x, 0 ≤ edge j g x) (un : ∀ x, 0 ≤ u x)
    (cap : ∀ j g, ∑ x, edge j g x ≤ units g * u j) :
    (∑ W ∈ K.powerset, ∑ xs ∈ D,
      largeSum (routeMenu D) xs.toFinset (fun j => edge (headOrder W j).val) *
        (purchase q xs r (K \ W).card * ∏ x ∈ K \ W, u x)) ≤
      ((upperRef q r first false (FirstBooks.K q)).getD z 0 : ℚ) / SCALE *
        ∏ x ∈ K, 26 * u x := by
  simp_rw [route_fiber q D en r first ageOk]
  refine all_splits K q r first z lo hiq hz (fun f => routeMenu (forAge D f)) ordered ?_ edge u nn un cap
  intro f _
  refine route_listed (fun xs h => en xs (mem_filter.mp h).1)
    (fun xs h => skip xs (mem_filter.mp h).1) (fun xs h => live xs (mem_filter.mp h).1) ?_
  intro xs hx
  obtain ⟨mem,eq⟩ := mem_filter.mp hx
  rw [tag xs mem,eq]

end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref

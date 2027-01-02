import Uniform2752LargeFirstReadRouteMenu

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

#print axioms route_total
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref

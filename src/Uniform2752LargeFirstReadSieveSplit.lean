import Uniform2752LargeFirstReadSievePurchase
import Uniform2752LargeFirstReadSieveAge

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

namespace Column

structure Listed (d : Menu) (r col : ℕ) (xs : Finset Arc → List Arc) : Prop where
  valid : Supported d 29
  sets : ∀ S ∈ d.sets, (xs S).toFinset = S
  nodup : ∀ S ∈ d.sets, (xs S).Nodup
  live : ∀ S ∈ d.sets, (xs S).length + (firstPlan 29 r).len (xs S) ≤ 29
  column : ∀ S ∈ d.sets, Profile.col S = col

variable {d : Menu} {r col i : ℕ} {xs : Finset Arc → List Arc}

theorem Listed.paid (a : Listed d r col xs) (z : ℕ) (p : Pick i) (hp : p ∈ d.picks i) :
    (Nat.choose (i+z) i : ℚ) * purchase (xs p.1) r z / 26^(i+z) ≤
      (columnPrices r col (min 7 (i+z)) i).rate (restOf p) (code p).1 := by
  obtain ⟨hs,del⟩ := d.valid hp
  by_cases small : z ≤ (firstPlan 29 r).len (xs p.1)
  case neg =>
    rw [purchase_zero (not_le.mp small),mul_zero,zero_div]
    let b := columnPrices r col (min 7 (i+z)) i
    exact b.nn a.valid (mem_image_of_mem _ hp) _
  rw [purchase_eq i small]
  have v : Profile.Valid (xs p.1).toFinset := by rw [a.sets _ hs]; exact a.valid.valid _ hs
  have skip : ¬ ((xs p.1).toFinset.card = 3 ∧ (missing (xs p.1).toFinset).card = 0) := by
    rw [a.sets _ hs]
    exact a.valid.skip _ hs
  have cut : Deletes (restOf p) ((xs p.1).toFinset,p.2) := by
    rw [a.sets _ hs]
    exact del
  have result := column_item v (a.nodup _ hs) (a.live _ hs) skip small cut
  have eq : Profile.col (xs p.1).toFinset = col := by rw [a.sets _ hs,a.column _ hs]
  rw [eq] at result
  exact result

#print axioms Listed.paid
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref

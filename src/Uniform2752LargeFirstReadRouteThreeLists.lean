import Uniform2752LargeFirstReadRouteThreeSum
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

theorem triple_len (q : ℕ) (xs : List Arc) (hx : xs ∈ triples) : (firstPlan q r).len xs = 0 := by
  apply empty_len
  have gap : missing xs.toFinset = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨mem,bad⟩ := mem_sdiff.mp hn
    exact bad ((triples_full xs hx).2 n mem)
  have eq : (gaps xs.toFinset).card = (missing xs.toFinset).card * 4 := depth_nine _
  rw [eq,gap,card_empty,zero_mul]

theorem triple_lists (k : Fin 3) (D : Finset (List Arc)) (j z : ℕ)
    (sub : D ⊆ allowedThree k j z)
    (F : ∀ xs, Finset (Fin ((firstPlan q r).len xs) → Small.Marker))
    (cost : Y → ℚ)
    (each : ∀ y ∈ D.sigma F, cost y ≤ (Small.fallNat r 3 : ℚ) / 2048^3) :
    ∑ y ∈ D.sigma F, cost y ≤ ((upperRef q r (6-k.val-j) true (FirstBooks.K q)).getD z 0 : ℚ) / SCALE := by
  rw [Finset.sum_sigma]
  refine three_sum q k r j z D sub _ ?_
  intro xs hx
  have eq : (firstPlan q r).len xs = 0 := triple_len q xs (mem_filter.mp (sub hx)).1
  have card : (F xs).card ≤ 1 := by
    refine card_le_one.mpr fun a _ b _ => ?_
    funext i
    have lt := i.isLt
    omega
  refine (sum_le_sum fun p hp => each ⟨xs,p⟩ (mem_sigma.mpr ⟨hx,hp⟩)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast card)

#print axioms triple_lists
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref

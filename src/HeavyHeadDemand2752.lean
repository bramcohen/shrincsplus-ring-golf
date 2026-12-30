import HeavyHeadNumeric2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

namespace Menus
open Donor Donor.Codes BandSites
variable {X : Type} [Fintype X] [DecidableEq X]
namespace Book
open Contacts.RootElim
variable (B : Book X)

open Contacts.Sieve Contacts.Sieve.Large.Direct.Late
variable (f : View) {x : X → Arc} {a : X → ℚ} {E : Finset X}

theorem demand_prod (xs : List Arc) (c k : ℕ) (p : Fin k → Marker) :
    coefficient (cellsAt xs) c (List.ofFn p) =
      (∏ j, Small.weight (gaps xs.toFinset) (p j)) / ↑(∏ j ∈ range k, (c-8*j)) := by
  induction k generalizing c with
  | zero => simp [coefficient]
  | succ k ih =>
    rw [List.ofFn_succ,coefficient,ih,Fin.prod_univ_succ,prod_range_succ']
    have eq (i : ℕ) : c - 8*(i+1) = c-8-8*i := by omega
    simp only [eq,Nat.mul_zero,Nat.sub_zero,Nat.cast_mul,cellsAt,Small.weight,div_eq_mul_inv,
      mul_inv_rev]
    ac_rfl

def extra (J : Finset X) (x : X → Arc) :=
  Contacts.Sieve.Family.surchargeAt (Contacts.Sieve.Family.directSet J x) x

theorem extra_ge (J : Finset X) (x : X → Arc) (i : X) : 1 ≤ extra J x i := by
  unfold extra Contacts.Sieve.Family.surchargeAt
  split
  · exact Large.Direct.surcharge_ge _
  exact le_rfl

theorem premium_product (J : Finset X) (x : X → Arc) (U : Finset X)
    (inj : Set.InjOn x (U ∩ J : Finset X)) :
    (∏ i ∈ U, extra J x i) = Contacts.Sieve.Family.premium ((U ∩ J).image x) := by
  let E := Contacts.Sieve.Family.directSet J x
  have sub : U ∩ E ⊆ U := inter_subset_left
  have same : ∏ i ∈ U ∩ E, extra J x i = ∏ i ∈ U, extra J x i := by
    refine prod_subset sub ?_
    intro i hi no
    exact if_neg (fun h => no (mem_inter.mpr ⟨hi,h⟩))
  rw [← same,Contacts.Sieve.Family.premium]
  have image : (U ∩ E).image x = retained ((U ∩ J).image x) :=
    Contacts.Sieve.Family.direct_image U
  rw [← image,prod_image]
  · exact prod_congr rfl fun i hi => if_pos (mem_inter.mp hi).2
  exact inj.mono fun i hi => mem_inter.mpr
    ⟨(mem_inter.mp hi).1,(mem_filter.mp (mem_inter.mp hi).2).1⟩

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.demand_prod
#print axioms MarkerTerms.Menus.Book.extra_ge
#print axioms MarkerTerms.Menus.Book.premium_product
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook

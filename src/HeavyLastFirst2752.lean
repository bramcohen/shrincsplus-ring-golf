import HeavyLastLift2752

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

open GuardPower.Exchange PhysicalRanks Target.Owners Donor
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Tips
theorem reflected (rev : Bool) (s : ℤ) (x y : Site) (j : ℤ) (l : 1 ≤ j) (h : j ≤ 255)
    (lo : 256 ≤ orient rev s x.val 8 % 2049) (hi : orient rev s x.val 8 % 2049 ≤ 511)
    (pin : same (orient rev s y.val 8) (1024+j)) : At safe x y := by
  let d := 1024+j-orient rev s x.val 8 % 2049
  have band : 514 ≤ d ∧ d ≤ 1023 := by unfold d; omega
  refine ⟨if rev then 2049-d else d,?_,?_⟩
  · cases rev <;> simp only [safe,Bool.false_eq_true,if_true,if_false] <;> omega
  unfold d
  cases rev <;> norm_num [orient,same,size] at pin ⊢ <;> omega

theorem first44 (p : Path) (t i : ℕ) (y : Site) (j : ℤ) (early : t < 36) (age : i ≤ 8)
    (date : t+1+i = 44) (inside : 0 < j ∧ j < size i)
    (pin : same (orient (!(p.dir t)) ((Ledger.target p).sibling t) y.val i) (1024+j)) :
    At safe (p.site 44) y := by
  have ei : i = 8 := by omega
  subst i
  have bound := Menus.Book.Destination.target_eight (Ledger.target p) t
  rw [show t+9 = 44 by omega] at bound
  norm_num [size] at inside
  exact reflected _ _ _ _ j (by omega) (by omega) bound.1 bound.2 pin

theorem outer44 (p : Path) (t : ℕ) (y : Site) (date : t+1 = 44)
    (pin : same y.val ((p.site (t+1)).val + 1024 + (if p.dir t then -1 else 2) : ℤ)) :
    At safe (p.site 44) y := by
  rw [date] at pin
  refine ⟨if p.dir t then 1023 else 1026,?_,?_⟩
  · cases p.dir t <;> norm_num [safe]
  cases e : p.dir t <;> norm_num [same,e] at pin ⊢ <;> omega

end Tips
end MarkerTerms
#print axioms MarkerTerms.Tips.reflected
#print axioms MarkerTerms.Tips.first44
#print axioms MarkerTerms.Tips.outer44
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook

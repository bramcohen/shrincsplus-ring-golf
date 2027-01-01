import HeavyExitNames2752
import HeavyNearName2752
import HeavyGuardBudget2752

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

open Target Target.Owners
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (orient same size size_succ)
namespace NearArc
variable {q : ℕ} (k : Fin 3) (r : Ticket) (j : ℕ)

open Donor


def nearCap (triple z : Bool) (n : ℕ) : ℚ :=
  Contacts.Sieve.Large.Direct.Frame.exitUnit triple n + if z then Contacts.Sieve.Large.Direct.Guard.lateExtra triple n else 0

theorem cap_nn (triple z : Bool) (n : ℕ) : 0 ≤ nearCap triple z n := by
  unfold nearCap Contacts.Sieve.Large.Direct.Frame.exitUnit Contacts.Sieve.Large.Direct.Guard.lateExtra
  split_ifs <;> norm_num

theorem near_cost (p : Path) (m s x dst : ℕ) (triple z : Bool)
    (age : m ≤ if triple then 1 else 5)
    (adj : adjacentRelease p ⟨j+1+m+1,s,x,dst⟩)
    (dest : if z then distant p s dst else normalTarget p s dst) :
    (Leg.mk (j+1+m+1) s x dst).delta * 2048 ≤ nearCap triple z (s-j) := by
  let d := Leg.mk (j+1+m+1) s x dst
  by_cases zero : d.delta = 0
  · change d.delta * 2048 ≤ _
    rw [zero,zero_mul]
    exact cap_nn _ _ _
  have lo := release_low p d adj z dest zero
  have hi := (d.support zero).2.1
  change s ≤ j+1+m+1+10 at hi
  have eq : d.lag = s-(j+1+m+1) := rfl
  change d.delta * 2048 ≤ _
  rw [d.exact_charge zero]
  rcases (show d.lag = 10 ∨ (d.lag = 9 ∧ z = true) by cases z <;> simp at lo ⊢ <;> omega)
    with h | ⟨h,rfl⟩
  · rw [h]
    unfold nearCap Contacts.Sieve.Large.Direct.Frame.exitUnit Contacts.Sieve.Large.Direct.Guard.lateExtra
    cases triple <;> simp only [Bool.false_eq_true,if_false,if_true] at age ⊢ <;>
      split_ifs <;> norm_num [lagCharge] <;> omega
  rw [h]
  unfold nearCap Contacts.Sieve.Large.Direct.Frame.exitUnit Contacts.Sieve.Large.Direct.Guard.lateExtra
  cases triple <;> simp only [Bool.false_eq_true,if_false,if_true] at age ⊢ <;>
    split_ifs <;> norm_num [lagCharge] <;> omega

theorem named_cost (u : Term q) (a : Bucket q) (hj : j < 36) {m : ℕ}
    (zero : zeroPrefix k r j hj (m+1)) (i : Fin q) (hi : Named u m i)
    (pass : passes (firstFrame k r j) (Event.tapes k a) (j+1) u)
    (out : a i ∉ arrival k r (j+1+m)) (s dst : ℕ) (triple z : Bool)
    (age : m ≤ if triple then 1 else 5)
    (dest : if z then distant (Event.path k r) s dst else normalTarget (Event.path k r) s dst) :
    (Leg.mk (j+1+m+1) s ((Event.path k (a i)).site (j+1+m+1)).val dst).delta * 2048 ≤
      nearCap triple z (s-j) := by
  have atSite := locate k r j u a hj (by cases triple <;> simp at age <;> omega) zero i hi pass
  have ne := mt (enters k r (a i) _ atSite).mpr out
  have same : Event.turn (a i) (j+1+m) = Event.turn r (j+1+m) := by
    cases h : Event.turn r (j+1+m) <;> cases g : Event.turn (a i) (j+1+m) <;>
      simp [h,g] at ne ⊢
  exact near_cost j _ m s _ dst triple z age
    (near_release (Event.path k r) (Event.path k (a i)) _ s dst atSite same) dest
end NearArc

end MarkerTerms

#print axioms MarkerTerms.NearArc.cap_nn
#print axioms MarkerTerms.NearArc.near_cost
#print axioms MarkerTerms.NearArc.named_cost
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook

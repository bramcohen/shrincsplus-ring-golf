import Uniform2754ChainRepairPhysicalDiscount
import Uniform2754ChainRepairPhysicalPoolView
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid
variable {c : Account} {N : ℕ} {p : Lane} {u : Visit} {r : Run}

def sound (c : Account) := ∀ b,0 ≤ c.fee b

theorem solvent (h : sound c) (N s : ℕ) (p : Lane) : 0 ≤ reserve N c s p := by
  unfold reserve
  split
  · simp only [settle,Bool.false_eq_true,if_false]
    split
    · exact Nat.cast_nonneg _
    exact h false
  unfold price
  split
  · exact div_nonneg (h true) (by decide)
  exact h true

theorem priceNN (h : sound c) (b : Bool) : 0 ≤ price c b := by
  unfold price
  split
  · exact div_nonneg (h true) (by decide)
  exact h true

theorem priceLe {i j : ℕ} (h : sound c) (a : i≤j) :
    price c (far c j) ≤ price c (far c i) := by
  have rel : far c i=true → far c j=true := by
    unfold far
    intro e
    apply decide_eq_true
    have x := of_decide_eq_true e
    cases c with
    | ordinary o =>
      cases o with
      | gone => exact le_trans x a
      | _ => contradiction
    | marked => exact le_trans x a
  unfold price
  split
  · split
    · exact le_rfl
    have := h true
    linarith
  split
  · exact False.elim (by solve_by_elim)
  exact le_rfl

theorem idleLe (h : sound c) (stop : s+4≤36) (a : Operation.idle.agrees p) :
    reserve N c (s+4) p ≤ reserve N c s (Operation.idle.advances (decide (s=32)) p) := by
  have ne : p≠.centered := fun e => Bool.false_ne_true (a.1.mpr e)
  cases p with
  | centered => contradiction
  | none => exact le_rfl
  | b =>
    by_cases j : s=32 <;> simp only [Operation.advances,j,decide_true,decide_false,if_true,
      Bool.false_eq_true,if_false,reserve,reduceCtorEq] <;> apply priceLe h <;>
      simp only [earliest] <;> split_ifs <;> omega
  | _ => apply priceLe h <;> simp only [Operation.advances,earliest] <;> (try split_ifs) <;> omega

theorem markerNN (u : Visit) (b : Bool) : 0 ≤ u.fee 1 b := by
  unfold Visit.fee Wide.Repair.tariff
  cases b <;> simp only [if_true,Bool.false_eq_true,if_false,Flex.reused,returned] <;>
    split <;> positivity

theorem markerLinear (u : Visit) (b : Bool) (M : ℚ) : u.fee M b = M * u.fee 1 b := by
  cases b <;> simp only [Visit.fee,Wide.Repair.tariff,if_true,Bool.false_eq_true,if_false,Flex.reused] <;>
    split <;> ring

theorem stillSound (h : sound c) (a : Act) : sound (a.target s c) := by
  intro b
  cases a with
  | idle => exact h b
  | ticket u d =>
    change 0 ≤ u.fee _ b
    rw [markerLinear]
    exact mul_nonneg (priceNN h d) (markerNN u b)
  | direct r d =>
    have z := priceNN h d
    simp only [Act.target,Credit.done]
    split <;> cases b <;> simp only [fee,Credit.fee,Bool.false_eq_true,if_false,if_true,
      directMass,again] <;> positivity

#print axioms idleLe
#print axioms stillSound
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


import HeavyOwnerGroups2752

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

namespace Target.Owners
open GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (k : Fin 3)

open Donor

def reads : List Hop → ℕ
  | [] => 0
  | h :: hs => (h.stop-h.leg.start) + reads hs

def affords : List Hop → List ℚ → Prop
  | [], [] => True
  | h :: hs, p :: ps => h.leg.mass ≤ p ∧ affords hs ps
  | _, _ => False

theorem legs {hs : List Hop} {ps : List ℚ} (ok : affords hs ps) :
    (hs.map Hop.price).prod ≤ ps.prod / 2^(reads hs) := by
  induction hs generalizing ps with
  | nil =>
    cases ps with
    | nil => simp [reads]
    | cons => exact False.elim ok
  | cons h hs ih =>
    cases ps with
    | nil => exact False.elim ok
    | cons p ps =>
      rw [affords] at ok
      have nn (a : Hop) : 0 ≤ a.leg.mass := by unfold Leg.mass; split <;> positivity
      rw [List.map_cons,List.prod_cons,List.prod_cons,reads,pow_add,← div_mul_div_comm]
      exact mul_le_mul (div_le_div_of_nonneg_right ok.1 (by positivity)) (ih ok.2)
        (List.prod_nonneg fun a ha => by
          obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
          exact div_nonneg (nn b) (by positivity))
        (div_nonneg ((nn h).trans ok.1) (by positivity))

variable {M X : Type} {n : ℕ}

def charges : {n : ℕ} → (Fin n → Donor.Contact M (Fin q) X) → M →
    (Fin n → Fin q) → Fin q → List ℚ
  | 0, _, _, _, _ => []
  | _+1, v, s, f, i =>
    let rest := charges (fun j => v j.succ) ((v 0).next s (f 0)) (fun j => f j.succ) i
    if i = f 0 then (v 0).cost s i :: rest else rest

theorem charges_prod (v : Fin n → Donor.Contact M (Fin q) X) (s : M)
    (f : Fin n → Fin q) (i : Fin q) :
    (charges v s f i).prod = labelPrice v s f i := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    by_cases h : i = f 0 <;> simp only [charges,labelPrice,h,if_true,if_false,
      List.prod_cons,one_mul,ih]

end Target.Owners

#print axioms Target.Owners.legs
#print axioms Target.Owners.charges_prod
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook

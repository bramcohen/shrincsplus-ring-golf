import Uniform2752InteriorJointActualPositions
import Uniform2752InteriorJointRunRead

/-! JointProfileBound2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Finset Contacts Paths Batch Law
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000
variable {q : ℕ} (k : Fin 3)
open Bands.Arrival.DatedOrders
open Uniform2752InteriorBandCore.Exact (rankAtom Atom MaskIn forced cutTest trim rankToken block)
variable {m : ℕ} (a : Bucket q) (r : Ticket) (b : Fin 11) (d : Recipe k q)
  (sub : ∀ s : Fin 44, d.removeAt s ⊆ arrive k a r s.val)
  (p : Fin m ≃ Tagged (extrasAt k a r b d))
local notation "C" => centersAt k a r (4*b.val)
local notation "D" => Tagged (requiredAt b d)
local notation "B" => BlockNames k a r (4*b.val)
local notation "ord" => physicalOrder k a r b d sub p
open Finset

theorem actualIndicator (M : MaskIn) (u : Fin m → AllowedDay M)
    (h : ∀ x : D, M.force = x.1.val+1) (days : ∀ i, (u i).val = (p i).1) (z : B → Fin 16) :
    (∏ x, if Padded k a r (4*b.val) x (z x) then (1:ℚ) else 0) =
    if centerCode k a r (4*b.val) = runCode (nameBirth ord M u) z then 1 else 0 := by
  rw [actualBirth k a r b d sub p M u h days]
  by_cases ok : ∀ x, Padded k a r (4*b.val) x (z x)
  · rw [if_pos ((readAll k a r (4*b.val) z).mp ok).symm]
    exact prod_eq_one fun x _ => if_pos (ok x)
  rw [if_neg (fun eq => ok ((readAll k a r (4*b.val) z).mpr eq.symm))]
  obtain ⟨x,hx⟩ := not_forall.mp ok
  exact prod_eq_zero (mem_univ x) (if_neg hx)

variable {H : Type} [Fintype H]

theorem fibreBudget {X : Type} (code : H → X) (g : X) (w : H → ℚ) (F : ℚ)
    (pos : 0 ≤ F) (pay : (∑ i, if code i = g then w i else 0) ≤ 1) :
    (∑ i, (if code i = g then w i else 0) * F) ≤ F := by
  rw [← sum_mul]
  exact mul_le_of_le_one_left pos pay

local notation "Y" => (B → Digit b)
local notation "Z" => (B → Fin 16)


theorem profileBound (M : MaskIn) (count : Fintype.card D = forced M) (F : Atom → ℚ)
    (W : H → (Fin m → AllowedDay M) → Digit b → Y → Z → ℚ)
    (pay : ∀ u t y z, (∑ i, W i u t y z) ≤ cutTest M.after F (foldAtoms
      (fun x => rankAtom b.val t (y x) (nameBirth ord M u x) (z x)) (nameList ord))) :
    (radix b.val : ℚ) * ((radix b.val : ℚ)*16)^(forced M+C.card+m) *
      (∑ i, avg fun t => ∑ u, avg fun y => avg (W i u t y)) ≤
    ((trim M.after ((List.finRange (radix b.val)).flatMap
      (fun t => block M (rankToken b.val t) 1 C.card m))).map F).sum := by
  rw [actualPositions k a r b d sub p M count F]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← avgSumObs (fun i t => ∑ u, avg fun y => avg (W i u t y))]
  apply avg_mono
  intro t
  rw [sum_comm]
  apply sum_le_sum
  intro u _
  rw [← avgSumObs (fun i y => avg (W i u t y))]
  apply avg_mono
  intro y
  rw [← avgSumObs (fun i => W i u t y)]
  exact avg_mono (pay u t y)

#print axioms actualIndicator
#print axioms fibreBudget
#print axioms profileBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites

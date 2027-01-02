import Uniform2752InteriorJointColumnPay
import Uniform2752InteriorHistoryProduct

/-! JointGuardMean2752. Freeze the guard labels before the rank average. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
variable {I : Type} [Fintype I] {q : ℕ}

def pin (v x : Column) : ℚ := if x = v then 1 else 0

def guardPins (k : Fin 3) (f : I → Fin q) (v : I → Column) (t : Column)
    (R : Core k → ℚ) (z : Law.Columns k q) :=
  (∏ i, pin (v i) (z.1 (f i)).1) * (R z.2.1 * pin t z.2.2.1)

theorem pinMean (k : Fin 3) (t : Column) :
    avg (fun z : Column × Event.Other k => pin t z.1) = 1 / 1020 := by
  letI : Nonempty (Event.Other k) := ⟨⟨0,by positivity⟩⟩
  rw [Law.avg_fst]
  unfold avg
  rw [cardColumn]
  simp [pin]

theorem helperMean (k : Fin 3) (f : I → Fin q) (inj : Function.Injective f)
    (v : I → Column) :
    avg (fun z : Fin q → Column × Event.Other k => ∏ i, pin (v i) (z (f i)).1) =
      (1/1020 : ℚ) ^ Fintype.card I := by
  letI : Nonempty (Event.Other k) := ⟨⟨0,by positivity⟩⟩
  let w : I → Column × Event.Other k → ℚ := fun i z => pin (v i) z.1
  refine (Law.avg_restrict f inj (fun z => ∏ i, w i (z i))).trans ?_
  rw [Law.avg_factors (B := fun _ : I => Column × Event.Other k) w]
  have one : ∀ i, avg (w i) = 1/1020 := fun i => pinMean k (v i)
  simp only [one,Finset.prod_const,Finset.card_univ]

theorem guardMean (k : Fin 3) (f : I → Fin q) (inj : Function.Injective f)
    (v : I → Column) (t : Column) (R : Core k → ℚ) :
    avg (guardPins k f v t R) = avg R / 1020^(1+Fintype.card I) := by
  let A := fun z : Fin q → Column × Event.Other k => ∏ i, pin (v i) (z (f i)).1
  let B := fun z : Column × Event.Other k => pin t z.1
  refine (Law.avg_rectangle A (fun z : Law.NonVector k => R z.1 * B z.2)).trans ?_
  rw [Law.avg_rectangle R B]
  have hA : avg A = (1/1020 : ℚ) ^ Fintype.card I := helperMean k f inj v
  have hB : avg B = 1/1020 := pinMean k t
  rw [hA,hB,pow_add,pow_one,div_pow,one_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem visiblePins (k : Fin 3) (f : I → Fin q) (v : I → Column) (t : Column)
    (R : Core k → ℚ) (used : Fin q → Bool) (away : ∀ i, used (f i) = false)
    (r : Law.GuardData k q) :
    guardPins k f v t R ((Law.splitOwners k q) (Law.visible used r)).2 =
    guardPins k f v t R ((Law.splitOwners k q) r).2 := by
  unfold guardPins
  refine congrArg (fun z : ℚ => z * (R r.2.1 * pin t r.2.2.1)) ?_
  refine prod_congr rfl fun i _ => ?_
  simp [Law.visible,Law.splitOwners,away]

theorem pricedOwners (k : Fin 3) (f : I → Fin q) (inj : Function.Injective f)
    (v : I → Column) (t : Column) (R : Core k → ℚ)
    (g : Law.GuardData k q → ℚ) (h : Fin q → Fin (Event.width k) → ℚ)
    (bound : ∀ r, g r ≤ (∏ l, h l (r.1 l).1) *
      guardPins k f v t R ((Law.splitOwners k q) r).2) :
    avg g ≤ (∏ l, avg (h l)) * (avg R / 1020^(1+Fintype.card I)) := by
  rw [← guardMean k f inj v t R]
  exact Law.owner_product g h _ bound

#print axioms pinMean
#print axioms helperMean
#print axioms guardMean
#print axioms visiblePins
#print axioms pricedOwners
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History

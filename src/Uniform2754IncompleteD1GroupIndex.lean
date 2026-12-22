import Uniform2754IncompleteD1TraceFees
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open Layout LateCount.Full.Alive.Prefix
variable {q : ℕ} {j : Fin 44}

def classes (q : ℕ) := (range (q+1) ×ˢ range 4).filter (fun z => z.2 ≤ z.1)

theorem classMem (q : ℕ) (z : ℕ × ℕ) :
    z ∈ classes q ↔ z.1 ≤ q ∧ z.2 < 4 ∧ z.2 ≤ z.1 := by
  simp only [classes,mem_filter,mem_product,mem_range]
  omega

def classRates (q : ℕ) (z : ℕ × ℕ) := summary q z.1 z.2

theorem classSize (q : ℕ) (z : ℕ × ℕ) (h : z ∈ classes q) :
    countSize (classRates q z) ≤ q := by
  obtain ⟨hc,_,hh⟩ := (classMem q z).mp h
  exact (summarySize _ _ _ hc hh).le

def groupIndex (k : Fin 3) (a : RouteCase q j) : ℕ × ℕ :=
  ((recent k a).card,highAt k a (endState k a))

theorem groupMem (k : Fin 3) (a : RouteCase q j) :
    groupIndex k a ∈ classes q := by
  rw [classMem]
  unfold groupIndex highAt
  dsimp only
  refine ⟨by simpa using card_le_univ (recent k a),?_,min_le_left _ _⟩
  apply lt_of_le_of_lt (min_le_right _ _)
  unfold highCount
  have one (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  exact Nat.lt_succ_of_le (Nat.add_le_add (Nat.add_le_add (one _) (one _)) (one _))

theorem groupFee (k : Fin 3) (a : RouteCase q j) (d : ℕ) :
    caseMass k j a * (caseProfile k j a).vector d ≤
      bestCharge k a * (classRates q (groupIndex k a)).vector d := by
  by_cases h : validRoute k a
  · have eq := bestFee k a h d
    unfold profileAt at eq
    rw [show (endState k a).count = (recent k a).card from pathCount k a h] at eq
    exact eq
  rw [illegalZero k a h,zero_mul]
  obtain ⟨s,hs⟩ := choicesExist k a
  have zero : chargeFor k a s = 0 := by
    unfold chargeFor releasedMass
    rw [illegalZero k a h,zero_mul]
  have e : bestCharge k a = 0 := le_antisymm
    (le_trans (Finset.inf'_le (chargeFor k a) hs) zero.le) (bestNN k a)
  rw [e,zero_mul]

def groupMass (k : Fin 3) (j : Fin 44) (q : ℕ) (z : ℕ × ℕ) :=
  ∑ a ∈ (univ : Finset (RouteCase q j)).filter (fun a => groupIndex k a = z), bestCharge k a

theorem momentGroups (k : Fin 3) (j : Fin 44) (i : Fin 28) (cost : ℕ × ℕ → ℕ)
    (w : ℕ) (scale : ℚ) (hs : 0 ≤ scale)
    (room : (1 + ∑ z ∈ classes (i.val+1), cost z) * 9^(i.val+1) < 2^w)
    (mass : ∀ z ∈ classes (i.val+1), groupMass k j (i.val+1) z * scale ≤ cost z)
    (d : ℕ) :
    (moments j k i d : ℚ) * scale ≤
      (d.factorial : ℚ) * _root_.Uniform2754.SideEval.Wide.digit w d
        (profileSum (classes (i.val+1)) cost (classRates (i.val+1)) w) * rateScale k j ^ d := by
  refine (mul_le_mul_of_nonneg_right (momentTrace j k i d) hs).trans ?_
  rw [traceCharges,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (scalePositive k j).le d)
  refine le_trans (mul_le_mul_of_nonneg_right
    (sum_le_sum (fun a _ => groupFee k a d)) hs) ?_
  exact partitionBound (β:=RouteCase (i.val+1) j) (bestCharge k)
    (fun a => (classRates (i.val+1) (groupIndex k a)).vector d) (bestNN k)
    (classes (i.val+1)) cost (classRates (i.val+1)) _ _ _ hs (classSize _)
    room (groupIndex k) (groupMem k) mass d (fun _ => le_rfl)

#print axioms momentGroups
#print axioms groupFee
#print axioms groupMem
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

import Uniform2752InteriorJointOccupied
import Uniform2752InteriorJointMinimal
import Uniform2752InteriorBandInitialSet
import Uniform2752InteriorFoldLaw

/-! JointStarts2752. Split off all owners before estimating turn histories. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 26000
variable {k : Fin 3} {q : ℕ}

abbrev StartVec (k : Fin 3) (q : ℕ) := Fin q → Fin (Event.width k)
abbrev StartRest (k : Fin 3) (q : ℕ) :=
  Fin q → Bits 44 × Vector11 × Column × Event.Other k

def splitStarts (k : Fin 3) (q : ℕ) : Bucket q ≃ StartVec k q × StartRest k q where
  toFun a := (fun i => (draw k (a i)).1.1,fun i => ((draw k (a i)).1.2,(draw k (a i)).2))
  invFun z i := (draw k).symm ((z.1 i,(z.2 i).1),(z.2 i).2)
  left_inv a := by
    funext i
    exact (draw k).symm_apply_apply (a i)
  right_inv z := by
    apply Prod.ext <;> funext i <;> simp

def startsFor (k : Fin 3) (I : Finset (Fin q)) (r : Ticket) : Finset (StartVec k q) :=
  univ.filter fun x => Boundary.centerSet (Event.owner k r) x = I

theorem startsCount (k : Fin 3) (I : Finset (Fin q)) (r : Ticket) :
    (startsFor k I r).card = (16*2^k.val-1)^(q-I.card) := by
  simpa only [Fintype.card_fin,Event.width] using Boundary.fixed_centers (Event.owner k r) I

theorem startsSite (k : Fin 3) (a : Bucket q) (r : Ticket) :
    centersAt k a r 0 = Boundary.centerSet (Event.owner k r) ((splitStarts k q a).1) := by
  ext i
  simp only [centersAt,Boundary.centerSet,mem_filter,mem_univ,true_and]
  change (Event.owner k (a i)).val = (Event.owner k r).val ↔
    Event.owner k (a i) = Event.owner k r
  exact Fin.ext_iff.symm

def restMean (k : Fin 3) (f : Draw q) (r : Ticket) (x : StartVec k q) :=
  avg fun y : StartRest k q => f ((splitStarts k q).symm (x,y)) r

def atStart (k : Fin 3) (I : Finset (Fin q)) (f : Draw q) (r : Ticket) :=
  (∑ x ∈ startsFor k I r, restMean k f r x) / (startsFor k I r).card

def startMean (k : Fin 3) (I : Finset (Fin q)) (f : Draw q) := avg (atStart k I f)

theorem startPos (k : Fin 3) (n : ℕ) : 0 < ((16*2^k.val-1 : ℕ) : ℚ)^n := by
  have h : 0 < 2^k.val := by positivity
  have h' : 0 < 16*2^k.val-1 := by omega
  exact pow_pos (Nat.cast_pos.mpr h') _

theorem ownerAverage (k : Fin 3) (I : Finset (Fin q)) (f : Draw q)
    (off : ∀ a r, centersAt k a r 0 ≠ I → f a r = 0) (r : Ticket) :
    avg (fun a => f a r) =
      atStart k I f r * (((16*2^k.val-1 : ℕ) : ℚ)^(q-I.card) / (16 * 2^k.val : ℚ)^q) := by
  rw [Law.avg_equiv (splitStarts k q),Law.avg_prod]
  change avg (restMean k f r) = _
  have e : ∑ x ∈ startsFor k I r, restMean k f r x = ∑ x, restMean k f r x := by
    apply sum_subset (subset_univ _)
    intro x _ miss
    have z (y : StartRest k q) : f ((splitStarts k q).symm (x,y)) r = 0 := by
      apply off
      rw [startsSite,Equiv.apply_symm_apply]
      exact fun h => miss (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [restMean,avg,z]
  have card : (Fintype.card (StartVec k q) : ℚ) = (16 * 2^k.val : ℚ)^q := by
    simp [StartVec,Event.width,Fintype.card_fun]
  have ne := (startPos k (q-I.card)).ne'
  unfold atStart
  rw [startsCount,e,Nat.cast_pow]
  change (∑ x, restMean k f r x) / (Fintype.card (StartVec k q) : ℚ) = _
  rw [card,← mul_div_assoc,div_mul_cancel₀ _ ne]

theorem startsExact (k : Fin 3) (I : Finset (Fin q)) (f : Draw q)
    (off : ∀ a r, centersAt k a r 0 ≠ I → f a r = 0) :
    normalized k f =
      ((16*2^k.val-1 : ℕ) : ℚ)^(q-I.card) * (startMean k I f * 2^200) := by
  have swap : avg (fun a => avg (f a)) = avg (fun r => avg (fun a => f a r)) := by
    unfold avg
    rw [← sum_div,← sum_div,div_div,div_div,sum_comm,mul_comm]
  unfold normalized
  rw [swap]
  simp_rw [ownerAverage k I f off]
  unfold startMean avg
  rw [← sum_mul]
  have pos : (16 * 2^k.val : ℚ)^q ≠ 0 := by positivity
  generalize (∑ r, atStart k I f r) = a
  generalize (Fintype.card Ticket : ℚ) = b
  let d := (16 * 2^k.val : ℚ)^q
  let n := ((16*2^k.val-1 : ℕ) : ℚ)^(q-I.card)
  calc
    _ = n * (a / b * 2^200) * (d / d) := by unfold n d; ring
    _ = _ := by rw [div_self (show d ≠ 0 from pos),mul_one]

variable {c : Case} {u : Trace11} {S : Source k q} {g : ℕ → ℚ} {w : Weight}

theorem startBound (I : Finset (Fin q)) (size : I.card = u.1.2.2.1.val) (o : Offsets) :
    normalized k (pairDraw S.family c u (I,o)) ≤
      allowance k q u g o * ∏ i, rowPrice k q u g w i ↔
    startMean k I (occupiedBill S c u (I,o)) * 2^200 ≤
      guardCost (g (finalState u).2.1.val) (finalState u).2.2.1.val o *
        ∏ i, rowPrice k q u g w i := by
  have e : pairDraw S.family c u (I,o) = occupiedBill S c u (I,o) :=
    funext fun a => funext fun r => pairOccupied S c u (I,o) a r
  have off : ∀ a r, centersAt k a r 0 ≠ I → occupiedBill S c u (I,o) a r = 0 := by
    intro a r ne
    unfold occupiedBill
    exact if_neg fun h => ne h.2.2.2
  rw [e,startsExact k I _ off,size,allowance,mul_assoc _ (guardCost _ _ _),
    mul_le_mul_iff_right₀ (startPos k _)]

def StartTests (S : Source k q) (c : Case) (u : Trace11) (g : ℕ → ℚ) (w : Weight) : Prop :=
  (∀ i, 0 ≤ rowPrice k q u g w i) ∧
  ∀ I ∈ powersetCard u.1.2.2.1.val (univ : Finset (Fin q)), ∀ d : Pattern,
    let o := repAt (finalState u).2.2.1.val d
    Viable (finalState u).2.2.1.val o →
      startMean k I (occupiedBill S c u (I,o)) * 2^200 ≤
        guardCost (g (finalState u).2.1.val) (finalState u).2.2.1.val o *
          ∏ i, rowPrice k q u g w i

theorem startTests_iff (hg : ∀ i, 0 ≤ g i) :
    StartTests S c u g w ↔ ScalarQuote S c u g w := by
  rw [← viable_iff hg]
  constructor
  · rintro ⟨nn,test⟩
    refine ⟨nn,fun I hi d hv => ?_⟩
    exact (startBound (S := S) (c := c) (u := u) (g := g) (w := w) I (mem_powersetCard.mp hi).2 (repAt _ d)).mpr (test I hi d hv)
  · rintro ⟨nn,test⟩
    refine ⟨nn,fun I hi d hv => ?_⟩
    exact (startBound (S := S) (c := c) (u := u) (g := g) (w := w) I (mem_powersetCard.mp hi).2 (repAt _ d)).mp (test I hi d hv)

#print axioms startsCount
#print axioms startsSite
#print axioms startPos
#print axioms ownerAverage
#print axioms startsExact
#print axioms startBound
#print axioms startTests_iff
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History

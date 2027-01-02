import Alias29ContactsPairVisible
import Alias29ContactsPairOrdered
import Alias29ContactsPairGate
import Alias29ContactsPairLinear
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
section
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Status} {w : Window}

def fictive (a t : ℕ) := Status.released (11-a) 0 t true
def reserveStatus (w : Window) : Status := if w.z=4 then fictive 3 1 else .pending
def surrogate (p : Palette 11 g w) (j : H) :=
  p.assign Status.centered (fictive 1 1) (fictive 2) (fictive 3) (reserveStatus w) j

theorem guardMono (a i j : ℕ) (h : a=2 ∨ a=3) (l : 1 ≤ i) (t : i ≤ j) (m : j ≤ 4) :
    guard a i ≤ guard a j := by
  rcases h with rfl|rfl <;> unfold guard <;> split_ifs <;> omega

def pairNum (a t : ℕ) := enter a 0 t
def chargeAt (f : ℕ → ℕ → ℕ) (a t : ℕ) := (f a t:ℚ)/2048

variable (p : Palette 11 g w)
theorem sameLive (j : H) : (surrogate p j).live = (g j).live := by
  have v := (legalAge (p.h.reach.1 j)).1
  unfold surrogate Palette.assign
  by_cases h : j∈atAge 11 g 0
  · rw [if_pos h,v.mp (mem_filter.mp h).2];rfl
  have e : (g j).live=false := Bool.eq_false_iff.mpr fun t => h (mem_filter.mpr ⟨mem_univ _,v.mpr t⟩)
  rw [if_neg h,e];unfold reserveStatus;split_ifs <;> rfl

theorem pairHigher (j : H) :
    (g j).pairRate ≤ (surrogate p j).pairRate := by
  let v : ℚ := if w.z=4 then 2/2048 else 1/2048
  have z : (g j).pairRate = chargeAt pairNum (ageAt 11 (g j)) (badge (g j)) := by
    rw [terminalPair (p.h.reach.1 j)]
    split
    · rename_i l;rw [l];norm_num [chargeAt,pairNum,enter]
    rfl
  rw [z]
  refine le_trans (p.dominate (chargeAt pairNum) v ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ j) ?_
  · intro a h i t _ l d
    apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℚ)≤2048)
    exact Nat.cast_le.mpr (monoEnter a 0 i t h l d)
  · intro;norm_num [chargeAt,pairNum,enter]
  · intro;norm_num [chargeAt,pairNum,enter]
  · intro;unfold v;split <;> norm_num [chargeAt,pairNum,enter]
  · unfold v;split <;> norm_num
  · norm_num [chargeAt,pairNum,enter]
  · intro;unfold v;split <;> norm_num [chargeAt,pairNum,enter]
  · intro h;norm_num [v,h,chargeAt,pairNum,enter]
  unfold surrogate Palette.assign v reserveStatus
  split_ifs <;> norm_num [chargeAt,pairNum,fictive,Status.pairRate,premium,enter]

theorem guardHigher (j : H) :
    (g j).guardRate ≤ (surrogate p j).guardRate := by
  let v : ℚ := if w.z=4 then 4/2048 else 1/2048
  rw [terminalGuard (p.h.reach.1 j)]
  refine le_trans (p.dominate (chargeAt guard) v ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ j) ?_
  · intro a h i t e l d
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (guardMono a i t h e l d)) (by norm_num : (0:ℚ)≤2048)
  · intro;norm_num [chargeAt,guard]
  · intro;norm_num [chargeAt,guard]
  · intro;unfold v;split <;> norm_num [chargeAt,guard]
  · unfold v;split <;> norm_num
  · norm_num [chargeAt,guard]
  · intro;unfold v;split <;> norm_num [chargeAt,guard]
  · intro h;norm_num [v,h,chargeAt,guard]
  unfold surrogate Palette.assign v reserveStatus
  split_ifs <;> norm_num [chargeAt,fictive,Status.guardRate,premium,guard]
#print axioms pairHigher
#print axioms guardHigher
end

section
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Status}
  {w : Window} (p : Palette 11 g w)

theorem moreMass (l : H → Option Bool) (d : Bool) :
    mixedCost g l d ≤ mixedCost (surrogate p) l d := by
  let a := signPath d
  have t (j : H) : Bounds (a.site 44) (filled a g j)
      (surrogate p j).live.toNat (surrogate p j).guardRate := by
    obtain ⟨x,y,z,k,_⟩ := validFilled a g j
    refine ⟨x,y,?_,fun s e => (k s e).trans (guardHigher p j),validGuard _⟩
    rw [sameLive];exact z
  have v := replace a (surrogate p) (filled a g) t l
  change mixedCost g l (a.dir 43) ≤ mixedCost (surrogate p) l (a.dir 43)
  rw [← mixedExact a g,← mixedExact a (surrogate p),momentEq]
  exact v

theorem moreRoles (l : H → Option Bool) (d : Bool) :
    roleFee g l d ≤ roleFee (surrogate p) l d := by
  have nz (j : H) : 0 ≤ endRate (g j) (l j) := by
    cases l j
    · exact zero_le_one
    exact Status.pairPos _
  have le (j : H) : endRate (g j) (l j) ≤ endRate (surrogate p j) (l j) := by
    cases l j
    · exact le_rfl
    exact pairHigher p j
  exact mul_le_mul (prod_le_prod (fun j _ => nz j) (fun j _ => le j))
    (moreMass p l d) (mixedPositive ..) (prod_nonneg (fun j _ => (nz j).trans (le j)))

theorem moreFinal (d i j : Bool) : finalFee d i j g ≤ finalFee d i j (surrogate p) := by
  unfold finalFee
  split_ifs
  · exact sum_le_sum fun _ _ => moreRoles p _ d
  · exact moreRoles p _ d
  exact le_rfl

def totalView {R : Type} [CommMonoid R] (w : Window) (q : ℕ) (F : Status → R) :=
  blockProduct w q (F .centered) (F (fictive 1 1))
    (fun t => F (fictive 2 t)) (fun t => F (fictive 3 t)) (F (reserveStatus w))

theorem viewProduct {R : Type} [CommMonoid R] (F : Status → R) :
    (∏ j, F (surrogate p j)) = totalView w (Fintype.card H) F := by
  unfold totalView
  apply p.factor
  intro j
  unfold surrogate Palette.assign
  split_ifs <;> rfl

def totalSum (w : Window) (q : ℕ) (F : Status → ℚ) :=
  (totalView w q (fun s => Multiplicative.ofAdd (F s))).toAdd

theorem viewSum (F : Status → ℚ) :
    (∑ j,F (surrogate p j)) = totalSum w (Fintype.card H) F := by
  rw [totalSum,←viewProduct p]
  simp

#print axioms moreFinal
#print axioms viewSum
end

variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Status}
  {w : Window} (p : Palette 11 g w)

def lastFactor (w : Window) (q : ℕ) :=
  (totalSum w q Status.pairRate)^2 - totalSum w q (fun s => s.pairRate^2)

def terms (q : ℕ) (w : Window) (i d : Bool) :=
  ∑ t : Column, PhysicalRanks.uniform t * ∑ m : Masks.Mask, Masks.sign m *
    (totalView w q (fun s => PhysicalRanks.price (oneKey t m) s.live.toNat s.guardRate) *
      (if i then fixedAvoid d false t m else 1))

theorem termsTrue (d : Bool) :
    withInner (surrogate p) d = terms (Fintype.card H) w true d := by
  unfold withInner terms
  apply sum_congr rfl
  intro t _
  congr 1
  apply sum_congr rfl
  intro m _
  rw [←viewProduct p,if_pos rfl]

theorem termsFalse (d : Bool) :
    roleFee (surrogate p) (fun _ => none) d = terms (Fintype.card H) w false d := by
  simp only [roleFee,endRate,prod_const_one,one_mul,mixedCost,discount,terms,Bool.false_eq_true,
    ↓reduceIte,mul_one]
  apply sum_congr rfl
  intro t _
  congr 1
  apply sum_congr rfl
  intro m _
  rw [←viewProduct p]

def terminal (q : ℕ) (i j : Bool) (w : Window) :=
  avg fun d => if i then lastFactor w q * terms q w true d
               else if j then terms q w false d else 0

theorem terminalBound (h : Fits 11 g w) (i j : Bool) :
    average finalFee i j g ≤ terminal (Fintype.card H) i j w := by
  obtain ⟨p⟩ := colorAll h
  apply avgMono
  intro d
  apply le_trans (moreFinal p d i j)
  cases i
  · simp [finalFee,termsFalse]
  apply le_trans (finalPair (surrogate p) d j)
  rw [termsTrue p,pairFee,lastFactor,←viewSum p,←viewSum p,if_pos rfl]
#print axioms terminalBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired

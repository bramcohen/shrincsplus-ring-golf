import Uniform2754HighSourceOrbitInnerDirection
import Uniform2754HighSourceOrbitReviewed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.OrbitBill
noncomputable section
set_option maxHeartbeats 3900000
set_option maxRecDepth 21000
section
open Contacts Finset Batch
open scoped Classical
def prior (k : Fin 3) (q : ℕ) :=
  if Active k q then (10:ℚ)^6 * npos k * Load.common k.val q else 0

def stage (k : Fin 3) (q i : ℕ) := prior k q * occurrenceCost (deepAt i) k q

theorem weightedEq (k : Fin 3) (q : ℕ) :
    weighted HighSource.before k q =
      ∑ j : Fin 44, if j.val < 26 then stage k q j.val else 0 := by
  unfold weighted HighSource.before stage prior
  split
  · rw [mul_sum]
    exact sum_congr rfl (fun j _ => by split <;> simp)
  simp

def earlyPrice (k : Fin 3) (q : ℕ) :=
    OrbitPrices.reduced k.val q + (allocation k.val q).gap +
    (allocation k.val q).prune + OrbitReviewed.increase true k.val q

theorem rest (slip : Fin 3 → ℕ → ℚ)
    (early : ∀ k i, i < 98 → Active k (i+1) →
      weighted HighSource.before k (i+1) ≤ (earlyPrice k (i+1):ℚ)/2^20 + slip k i)
    (late : ∀ k e, AtEndpoint k e → EndpointQuote k e)
    (reserve : (∑ k : Fin 3,∑ i ∈ range 98,if Active k (i+1) then slip k i else 0)
      ≤ OrbitPrices.reserve) :
    largeBill (during deepRate) ≤
      ((OrbitReviewed.total true false false:ℚ)/2^20 + OrbitPrices.reserve)/10^6 := by
  rw [le_div_iff₀ (by norm_num : (0:ℚ)<10^6),mul_comm,billIdentity]
  refine le_trans ?_ (add_le_add_right reserve _)
  unfold OrbitReviewed.total
  push_cast
  simp only [sum_div,←sum_add_distrib]
  apply sum_le_sum
  intro k _
  apply sum_le_sum
  intro i hi
  have left : weighted HighSource.before k (i+1) ≤ (earlyPrice k (i+1):ℚ)/2^20 +
      (if Active k (i+1) then slip k i else 0) := by
    by_cases a : Active k (i+1)
    · rw [if_pos a];exact early k i (mem_range.mp hi) a
    rw [weighted,if_neg a,if_neg a]
    positivity
  have right : grouped k i ≤ ((allocation k.val (i+1)).late:ℚ)/2^20 := by
    by_cases a : AtEndpoint k i
    · exact (groupLift k i).trans (late k i a)
    have g : grouped k i=0 := by
      apply sum_eq_zero
      intro j hj
      by_cases m : dest k (j+1)=i
      · have n : ¬Active k (j+1) := fun r => a ⟨j,mem_range.mp hj,r,m⟩
        simp only [if_pos m,weighted,if_neg n]
      exact if_neg m
    rw [g]
    positivity
  simp only [OrbitSpare.optionRow,Bool.false_eq_true,if_false,tsub_zero,Nat.cast_add]
  simp only [earlyPrice,Nat.cast_add] at left
  linarith only [left,right]
#print axioms rest
end

open Finset Contacts Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable (k : Fin 3) (n i h : ℕ) (hh : h≤11)

def classOf (m : ℕ) : Fin 9 := ⟨min 8 (m-3),by exact Nat.lt_succ_of_le (min_le_left ..)⟩

def completeClass (i h : ℕ) (hh : h≤11) (j : Fin 9) : Occurrence :=
  fun k n b x => whole i h k n b x ∧ classOf (selected k n i h hh x b).length=j

theorem counted (x : Ticket) (b : Bucket n) (j : Fin 9)
    (e : completeClass i h hh j k n b x) :
    3 ≤ (selected k n i h hh x b).length ∧
    ((j.val < 8 → (selected k n i h hh x b).length = j.val+3) ∧
      (j.val = 8 → 11 ≤ (selected k n i h hh x b).length)) := by
  have len : 3 ≤ (selected k n i h hh x b).length := by
    rw [selected,dif_pos e.1]
    exact (physicalShapes k n i h x b e.1 hh).choose_spec.2.1
  have e' : min 8 ((selected k n i h hh x b).length-3)=j.val := congrArg Fin.val e.2
  omega

theorem classes (x : Ticket) (b : Bucket n) :
    Masks.ind (whole i h k n b x) =
      ∑ j,Masks.ind (completeClass i h hh j k n b x) := by
  by_cases e : whole i h k n b x
  · simp [completeClass,Masks.ind,e]
  simp [completeClass,Masks.ind,e]

theorem exactClasses :
    occurrenceCost (deepAt i) k n =
    (∑ j,occurrenceCost (completeClass i h hh j) k n)+occurrenceCost (partialAt i h) k n := by
  rw [partition k n i h]
  congr 1
  unfold occurrenceCost
  simp_rw [classes k n i h hh,avgSeries,mul_sum,avgSeries]

theorem three :
    occurrenceCost (completeClass i h hh 0) k n = occurrenceCost (selectedThree i h hh) k n := by
  unfold occurrenceCost
  have law (b : Bucket n) (x : Ticket) :
      completeClass i h hh 0 k n b x ↔ selectedThree i h hh k n b x := by
    constructor
    · intro e
      exact ⟨e.1,(counted k n i h hh x b _ e).2.1 (by decide)⟩
    intro e
    exact ⟨e.1,by rw [e.2];rfl⟩
  simp_rw [law]

theorem shortClass (hi : i<44) (j : Fin 9) (short : j.val < 8) :
    occurrenceCost (completeClass i h hh j) k n ≤ Load.unitCap k *
      avg (fun y => ∑ g ∈ templates h (j.val+3),roleQuote k y i n hi g) := by
  refine casesCost k n _ (fun _ => templates h (j.val+3))
    (fun y g b => ∃ f : Fin g.length ↪ Fin n, fixedRole k y i g f b)
    (fun y => roleQuote k y i n hi) ?_ (fun y g _ => roleCeiling k y i hi g)
  intro y b e
  have len := (counted k n i h hh y b _ e).2.1 short
  rw [selected,dif_pos e.1] at len
  obtain ⟨w,_,_⟩ := (physicalShapes k n i h y b e.1 hh).choose_spec
  have key := Cover.enumerated w hh
  rw [←len]
  exact ⟨_,List.mem_toFinset.mpr key,
    injectRoles k y i hh b ⟨e.1.1.2,fun t _ l => e.1.1.1.1 t l,e.1.1.1.2⟩ _ w (by omega)⟩
#print axioms exactClasses
#print axioms three
#print axioms shortClass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.OrbitBill

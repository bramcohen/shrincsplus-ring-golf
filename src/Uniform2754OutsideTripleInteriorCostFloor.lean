import Uniform2754OutsideTripleInteriorFloor
import Uniform2754OutsideTripleInteriorTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Schedule
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

private theorem cheap {d : ℕ} (hd : d≤3) (c : ℕ) : 1/256 ≤ rate 10 6 d (c,0) := by
  let v := duration 6 c
  have lv : 7 ≤ v := by unfold v duration;omega
  have hv : v ≤ 11 := by unfold v duration;omega
  have nn : 0 ≤ unit 11 v := by interval_cases v <;> norm_num [unit]
  have q : (7:ℚ) ≤ ((10-d:ℕ):ℚ) := by exact_mod_cast (show 7 ≤ 10-d by omega)
  have h : 1/256 ≤ 7*unit 11 v + (unit 9 v - unit 11 v) + (unit 10 v - unit 11 v) := by
    interval_cases v <;> norm_num [unit]
  exact h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right q nn) le_rfl) le_rfl)
  
private theorem forced (P : Narrow.GroupTable 10 6) {d b p : ℕ} (hd : d≤3) (hb : b<62) (hp : p≤b)
    (e : Token) (mem : e∈Narrow.wholeCandidates (Narrow.width 10 6) b p)
    {u : ℚ} (hu : u≤1) (h : u ≤ P.price (d+1) (wholeJump e) (b+1)) :
    u/256 ≤ P.price d b p := by
  rcases P.step d b p (by omega) hb hp with high|step
  · linarith
  let g := fun z : Token => if z=e then (1/256:ℚ) else 0
  have cost (E : Finset Token) : (∑ z∈E,g z) ≤ 1/256 := by
    by_cases he : e∈E
    · rw [sum_eq_single_of_mem e he]
      · simp [g]
      intro z _ ne
      simp [g,ne]
    rw [sum_eq_zero (fun z hz => if_neg (show z ≠ e by rintro rfl; contradiction))]
    norm_num
  have val := step 1 g zero_le_one (fun _ _ => ite_nonneg (by norm_num) le_rfl) (by
    intro c l E _
    rw [mul_one]
    exact (cost E).trans (cheap hd c))
  rw [mul_one,sum_eq_single_of_mem e mem] at val
  · simp only [g,if_true] at val
    linarith
  intro z _ ne
  simp [g,ne]

theorem floorPrice (P : Narrow.GroupTable 10 6) : 1/256^4 ≤ P.price 0 0 0 := by
  have fin : 1 ≤ P.price 4 72 57 := P.close 4 72 57 (by decide) (by decide) (by decide)
  have a := forced (d:=3) (b:=56) (p:=41) P (by decide) (by decide) (by decide) (2,4)
    (Narrow.wholeMem.mpr ⟨(mem_tokens _).mpr (by decide),by decide⟩) (by norm_num) fin
  have b := forced (d:=2) (b:=40) (p:=33) P (by decide) (by decide) (by decide) (2,3)
    (Narrow.wholeMem.mpr ⟨(mem_tokens _).mpr (by decide),by decide⟩) (by norm_num) a
  have c := forced (d:=1) (b:=32) (p:=1) P (by decide) (by decide) (by decide) (2,2)
    (Narrow.wholeMem.mpr ⟨(mem_tokens _).mpr (by decide),by decide⟩) (by norm_num) b
  have e := forced (d:=0) (b:=0) (p:=0) P (by decide) (by decide) (by decide) (0,0)
    (Narrow.wholeMem.mpr ⟨(mem_tokens _).mpr (by decide),by decide⟩) (by norm_num) c
  norm_num at e ⊢
  exact e

theorem droppingTooLarge (P : Narrow.GroupTable 10 6) :
    2000 ≤ P.price 0 0 0 * (Load.commonPrice 0 9 * occurrenceCost headGuard 0 10) := by
  exact le_trans (by norm_num : (2000:ℚ) ≤ 1/256^4 * 10^13)
    (mul_le_mul (floorPrice P) prefixTooLarge (by norm_num) (P.nn _ _ _))

theorem multiplierFloor : 1/2047^4 ≤ Narrow.multiplier 10 6 :=
  le_trans (by norm_num : (1:ℚ)/2047^4 ≤ 1/256^4) (floorPrice (Narrow.checked 10 6))

theorem droppingMultiplier :
    2000 ≤ Narrow.multiplier 10 6 * (Load.commonPrice 0 9 * occurrenceCost headGuard 0 10) :=
  droppingTooLarge (Narrow.checked 10 6)

#print axioms multiplierFloor
#print axioms droppingMultiplier
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior

import TraceExact
namespace Short2755.Primary.Trio.Track
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

abbrev Rate := ℚ × ℚ
-- First coordinate stays quiet, second coordinate triggers.
def poly : List Rate → ℕ → ℚ
  | [], r => if r=0 then 1 else 0
  | a::l,r => a.1*poly l r + a.2*(if r=0 then 0 else poly l (r-1))

variable {J : Type} [DecidableEq J] (f : J → Rate)

def weight (s u : Finset J) :=
  (∏ j ∈ u, (f j).2) * (∏ j ∈ s \ u, (f j).1)
def coef (s : Finset J) (r : ℕ) :=
  ∑ u ∈ s.powerset, if u.card=r then weight f s u else 0

theorem quietWeight {s u : Finset J} {j : J} (h : j ∉ s) (a : u ⊆ s) :
    weight f (insert j s) u = (f j).1 * weight f s u := by
  have e : insert j s \ u = insert j (s \ u) := by
    ext k
    simp only [mem_sdiff,mem_insert]
    by_cases k=j
    · subst k; simp [show j ∉ u from fun t => h (a t)]
    · tauto
  unfold weight
  rw [e,prod_insert (show j ∉ s \ u from fun t => h (mem_sdiff.mp t).1)]
  ring

theorem hitWeight {s u : Finset J} {j : J} (h : j ∉ s) (a : u ⊆ s) :
    weight f (insert j s) (insert j u) = (f j).2 * weight f s u := by
  have e : insert j s \ insert j u = s \ u := by
    ext k
    simp only [mem_sdiff,mem_insert]
    by_cases k=j
    · subst k; simp [h]
    · tauto
  unfold weight
  rw [e,prod_insert (show j ∉ u from fun t => h (a t))]
  ring

theorem nextCoef {s : Finset J} {j : J} (h : j ∉ s) (r : ℕ) :
    coef f (insert j s) r =
      (f j).1 * coef f s r + (f j).2 * (if r=0 then 0 else coef f s (r-1)) := by
  unfold coef
  have e : (if r=0 then 0 else ∑ u ∈ s.powerset, if u.card=r-1 then weight f s u else 0) =
      ∑ u ∈ s.powerset, if r=0 then 0 else if u.card=r-1 then weight f s u else 0 := by
    by_cases k : r=0 <;> simp only [k,if_true,if_false,sum_const_zero]
  rw [sum_powerset_insert h,mul_sum,e,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro u hu
    rw [quietWeight f h (mem_powerset.mp hu)]
    split <;> simp
  · apply sum_congr rfl
    intro u hu
    have a := mem_powerset.mp hu
    rw [hitWeight f h a,card_insert_of_notMem (show j ∉ u from fun t => h (a t))]
    split_ifs <;> first | rfl | omega | ring

theorem countCoef (xs : List J) (h : xs.Nodup) (r : ℕ) :
    coef f xs.toFinset r = poly (xs.map f) r := by
  induction xs generalizing r with
  | nil => cases r <;> norm_num [coef,poly,weight]
  | cons j l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons,nextCoef f (by simpa using a),List.map_cons,poly,ih b,ih b]

theorem groupCost (xs : List J) (h : xs.Nodup) (g : ℕ → ℚ) :
    (∑ u ∈ xs.toFinset.powerset, weight f xs.toFinset u * g u.card) =
      ∑ r ∈ range (xs.length+1), poly (xs.map f) r * g r := by
  simp_rw [←countCoef f xs h,coef,sum_mul]
  rw [sum_comm (s:=range _)]
  apply sum_congr rfl
  intro u hu
  have a := card_le_card (mem_powerset.mp hu)
  rw [List.toFinset_card_of_nodup h] at a
  rw [sum_eq_single u.card]
  · rw [if_pos rfl]
  · intro k _ hk
    rw [if_neg (Ne.symm hk),zero_mul]
  · exact fun h => (h (mem_range.mpr (by omega))).elim

#print axioms groupCost
end
end Short2755.Primary.Trio.Track

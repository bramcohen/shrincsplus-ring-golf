import Uniform2754HighSourceDistinct
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable (k : Fin 3) (x : Ticket)

theorem originMass :
    probability (fun y => follows k x y 0) ≤ 1/Event.width k := by
  have e (y : Ticket) : Masks.ind (follows k x y 0) =
      if Event.owner k y=Event.owner k x then (1:ℚ) else 0 := by
    have eq : follows k x y 0 ↔ Event.owner k y=Event.owner k x := by
      constructor
      · intro h
        exact Fin.ext (congrArg (@Fin.val 2049) (h 0 le_rfl))
      intro h j hj
      rw [show j=0 by omega]
      exact Fin.ext (congrArg (@Fin.val (Event.width k)) h)
    simp [Masks.ind,eq]
  simp only [probability,e]
  rw [ticketAxes k (fun u _ _ => if u=Event.owner k x then 1 else 0)]
  simp only [avgConst]
  simp [avg]

theorem followMass (t : ℕ) (ht : t≤46) :
    probability (fun y => follows k x y t) ≤ 1 / ((Event.width k:ℚ)*2^t) := by
  induction t with
  | zero => simpa using originMass k x
  | succ t ih =>
    have h : Exposed k t (fun y => follows k x y t) := by
      intro a ha n y b state j hj
      rw [Wide.start k y a b (by omega) (by omega)]
      exact state j hj
    have u := pointAfter h (Nat.le_succ t) ht ((Event.path k x).site (t+1))
    rw [show min 11 (t+1-t)=1 by omega,pow_one] at u
    refine le_trans ?_ (u.trans ?_)
    · apply probMono
      exact fun _ h => ⟨fun j hj => h j (by omega),h _ le_rfl⟩
    refine le_trans (mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num : (0:ℚ)≤1/2)) ?_
    rw [pow_succ,div_mul_div_comm,one_mul,mul_assoc]

theorem pointwise (i : ℕ) (y : Ticket) (f : Mode i → ℚ) (B : ℚ) (nn : 0≤B)
    (u : ∀ m, track k x i m y → f m≤B) :
    ∑ m, f m * Masks.ind (track k x i m y) ≤ B := by
  by_cases h : ∃ m, track k x i m y
  · obtain ⟨m,q⟩ := h
    rw [sum_eq_single m]
    · simpa [Masks.ind,q] using u m q
    · intro l _ h
      have t : ¬track k x i l y := fun g => h (trackUnique k x y g q)
      simp [Masks.ind,t]
    simp
  simpa [Masks.ind,not_exists.mp h] using nn

theorem totalMass (i : ℕ) : singleMass k x i ≤ 1 := by
  have p (y : Ticket) := pointwise k x i y (fun _ => 1) 1 (by norm_num) (fun _ _ => le_rfl)
  have b := avgMono p
  simp only [one_mul,avgSeries,avgConst] at b
  exact b

def perMarker (k : Fin 3) (i : ℕ) :=
  (1 + 1 / ((Event.width k:ℚ)*2^cutoff i)) * (degreeScale k.val (i+1)/2048)

theorem totalMarked (i : ℕ) (hi : i<44) : singleMarked k x i ≤ perMarker k i := by
  have p (y : Ticket) := pointwise k x i y (multiplier i)
    (1 + Masks.ind (follows k x y (cutoff i)))
    (by unfold Masks.ind;split <;> norm_num) (feeBound k x y)
  have b := avgMono p
  rw [avgSeries,avgPlus,avgConst] at b
  simp only [avgTimes] at b
  have u := followMass k x (cutoff i) ((cutoffLe i).trans (by omega))
  have nn : 0 ≤ degreeScale k.val (i+1) := le_trans (by norm_num : (0:ℚ)≤1) (le_max_left ..)
  unfold singleMarked perMarker
  simp only [singleFee,←mul_assoc,←sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold probability
  have t := b.trans (add_le_add le_rfl u)
  simpa only [mul_comm] using t
#print axioms totalMass
#print axioms totalMarked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

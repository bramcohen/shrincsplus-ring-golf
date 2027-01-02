import Uniform2754HighSourceCollapse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
section
open Contacts Finset Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
variable (k : Fin 3) (x y : Ticket) {i : ℕ}

theorem depDiff (j : Fin i) (d : Bool) (m : track k x i (some (some (j,d))) y) :
    (Event.path k y).site (j.val+1) ≠ (Event.path k x).site (j.val+1) := by
  intro e
  have q := m.2
  rw [e] at q
  have h := (releaseFrame (Event.path k x) i (j.val+1)).zeroSite
  have s : ((if d then 1 else -1 : ℤ) % 2049) = (0:ℤ)%2049 := Eq.trans q.symm h
  cases d <;> norm_num at s

theorem sameOrigin (m : Mode i) (q : track k x i m y) (h : m≠none) :
    Event.owner k y=Event.owner k x := by
  apply Fin.ext
  rcases m with _|(_|⟨j,b⟩)
  · contradiction
  · exact congrArg (@Fin.val 2049) (q.1 0 (by omega))
  exact congrArg (@Fin.val 2049) (q.1 0 (by omega))

theorem trackUnique {l m : Mode i} (a : track k x i l y) (b : track k x i m y) : l=m := by
  by_cases u : l=none
  · subst l
    by_contra v
    exact a (sameOrigin k x y m b (Ne.symm v))
  by_cases v : m=none
  · subst m
    exact (b (sameOrigin k x y l a u)).elim
  rcases l with _|(_|⟨j,d⟩) <;> rcases m with _|(_|⟨z,e⟩) <;> try contradiction
  · rfl
  · exact (depDiff k x y z e b (a.1 _ (by omega))).elim
  · exact (depDiff k x y j d a (b.1 _ (by omega))).elim
  have eq : j=z := by
    rcases lt_trichotomy j.val z.val with l|l|l
    · exact (depDiff k x y j d a (b.1 _ (by omega))).elim
    · exact Fin.ext l
    exact (depDiff k x y z e b (a.1 _ (by omega))).elim
  subst z
  have s : ((if d then 1 else -1 : ℤ)%2049)=((if e then 1 else -1 : ℤ)%2049) :=
    Eq.trans a.2.symm b.2
  cases d <;> cases e <;> norm_num at s <;> rfl

def cutoff (i : ℕ) := i-i%4-(if i%4≥2 then 8 else 12)
theorem cutoffLe (i : ℕ) : cutoff i ≤ i := by unfold cutoff;split <;> omega

theorem feeBound (m : Mode i) (a : track k x i m y) :
    multiplier i m ≤ 1 + Masks.ind (follows k x y (cutoff i)) := by
  rcases m with _|(_|⟨j,b⟩)
  · simp [multiplier,Masks.ind]
    split <;> norm_num
  · have z : follows k x y (cutoff i) :=
      fun u h => a.1 u (h.trans ((cutoffLe i).trans (Nat.le_succ _)))
    norm_num [multiplier,Masks.ind,z]
  have p : priorFee (gap (some (some (j,b))))=1 := by cases b <;> simp [gap,priorFee]
  by_cases h : j.val+1≤cutoff i
  · have f : baseFee (i+1) (time (some (some (j,b))))=1 := by
      simp only [baseFee,time,Nat.add_sub_cancel]
      unfold cutoff at h
      split_ifs at * <;> omega
    simp [multiplier,p,f,Masks.ind]
    split <;> norm_num
  have z : follows k x y (cutoff i) := fun u l => a.1 u (by omega)
  have f : baseFee (i+1) (time (some (some (j,b))))≤2 := by
    unfold baseFee;dsimp;split <;> decide
  simp [multiplier,p,Masks.ind,z]
  exact_mod_cast f
#print axioms trackUnique
#print axioms feeBound
end

open Contacts Batch Finset Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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

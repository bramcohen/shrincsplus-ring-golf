import Uniform2754ChainLateProofOwnerLaw

/-! The excluded owner removes a complete dyadic segment, including all its full laps. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable (k : Fin 3) {t : ℕ}

theorem pointSegment (l n : ℕ) (s : Site) :
    segment l n (fun u => Masks.ind (u = s)) = (visitCount l n s : ℚ) := by
  rw [sparseSegment l n _ {s}]
  · simp [Masks.ind]
  · intro u h
    simp only [mem_singleton] at h
    simp [Masks.ind,h]

def offOwner (k : Fin 3) (a : Fin (Event.width k)) (y : Ticket) :=
  (Event.path k y).site 0 ≠ ringSite a.val

theorem offPoint (ht : t ≤ 46) (a : Fin (Event.width k)) (s : Site) :
    probability (fun y => offOwner k a y ∧ (Event.path k y).site t = s) =
      ((visitCount 0 (Event.width k * 2^t) s : ℚ) - visitCount (a.val * 2^t) (2^t) s) /
        (Event.width k * 2^t : ℚ) := by
  let f := fun u : Site => Masks.ind (u = s)
  let on := fun y => if (Event.path k y).site 0 = ringSite a.val then
      f ((Event.path k y).site t) else 0
  let off := fun y => Masks.ind (offOwner k a y ∧ (Event.path k y).site t = s)
  have e (y : Ticket) : off y + on y = f ((Event.path k y).site t) := by
    by_cases h : (Event.path k y).site 0 = ringSite a.val <;>
      simp [off,on,f,offOwner,Masks.ind,h]
  have total := avgPlus off on
  simp_rw [e] at total
  change avg off = _
  rw [sub_div,eq_sub_iff_add_eq]
  unfold on f at total
  rw [siteMean k ht (fun u => Masks.ind (u = s)),
    startMean k ht a (fun u => Masks.ind (u = s)),pointSegment,pointSegment] at total
  exact total.symm

def offCount (width t : ℕ) :=
  (width * 2^t + 2048) / 2049 - 2^t / 2049

theorem offBound (ht : t ≤ 46) (a : Fin (Event.width k)) (s : Site) :
    probability (fun y => offOwner k a y ∧ (Event.path k y).site t = s) ≤
      (offCount (Event.width k) t : ℚ) / (Event.width k * 2^t : ℚ) := by
  rw [offPoint k ht]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sub_le_iff_le_add]
  exact_mod_cast (show visitCount 0 (Event.width k * 2^t) s ≤
      offCount (Event.width k) t + visitCount (a.val * 2^t) (2^t) s from by
    rw [visitFormula,visitFormula]
    unfold offCount
    split_ifs <;> omega)

theorem offProb (a : Fin (Event.width k)) :
    probability (offOwner k a) = ((Event.width k:ℚ)-1) / Event.width k := by
  let on := fun y : Ticket => if (Event.path k y).site 0 = ringSite a.val then (1:ℚ) else 0
  have e (y : Ticket) : Masks.ind (offOwner k a y) + on y = 1 := by
    by_cases h : (Event.path k y).site 0 = ringSite a.val <;>
      simp [offOwner,Masks.ind,on,h]
  have total := avgPlus (fun y => Masks.ind (offOwner k a y)) on
  simp_rw [e,avgConst] at total
  have h : avg on = 1 / Event.width k := by
    simpa only [segment,pow_zero,mul_one,range_one,sum_singleton] using
      startMean k (t:=0) (by decide) a (fun _ => 1)
  have ne : (Event.width k : ℚ) ≠ 0 := by exact_mod_cast (Event.limits k).1.ne'
  unfold probability
  rw [sub_div,div_self ne,eq_sub_iff_add_eq,←h]
  exact total.symm

def initialRate (width t : ℕ) :=
  (offCount width t : ℚ) / (((width:ℚ)-1) * 2^t)

theorem offRate (ht : t ≤ 46) (a : Fin (Event.width k)) (s : Site) :
    probability (fun y => offOwner k a y ∧ (Event.path k y).site t = s) ≤
      probability (offOwner k a) * initialRate (Event.width k) t := by
  refine (offBound k ht a s).trans (le_of_eq ?_)
  rw [offProb,initialRate]
  have lt : 1 < Event.width k := by fin_cases k <;> decide
  have pos : 1 < (Event.width k : ℚ) := by exact_mod_cast lt
  have ne : (Event.width k : ℚ) - 1 ≠ 0 := (sub_pos.mpr pos).ne'
  field_simp

#print axioms offRate
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full

import Uniform2754IncompleteWaveSplit
import Uniform2754IncompletePolicy
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteSlots (Weight row unit sone)

def portion (w : Weight) (v : ℕ) := (min v w.w : ℚ≥0) / (v : ℚ≥0)

def fraction (ws : List Weight) (v j l e : ℕ) :=
  (ws.map fun w => portion w v * row w 1 j l e).sum

theorem fractionEq (ws : List Weight) (v j l e : ℕ) :
    fraction ws v j l e = unit ws v j l e := by
  unfold fraction unit
  by_cases h : j = 1 ∧ l ≤ 1 ∧ e ≤ 1
  · rw [if_pos h]
    apply congrArg List.sum
    apply List.map_congr_left
    intro w _
    obtain ⟨rfl,hl,he⟩ := h
    by_cases a : (if w.e then 1 else 0) = e
    · rw [if_pos a,row,if_pos ⟨rfl,hl,a.symm⟩]
      interval_cases l <;> norm_num [portion,div_eq_mul_inv] <;> ring
    rw [if_neg a,row,if_neg (fun m => a m.2.2.symm),mul_zero]
  rw [if_neg h]
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have bad : ¬(j = 1 ∧ l ≤ 1 ∧ e = (if w.e then 1 else 0)) := by
      rintro ⟨p,q,r⟩
      exact h ⟨p,q,by rw [r]; split <;> decide⟩
    rw [List.map_cons,List.sum_cons,ih,add_zero,row,if_neg bad,mul_zero]

theorem fractionQuota (ws : List (Weight × ℕ)) (v : ℕ) (pos : 0 < v)
    (paid : v ≤ _root_.Uniform2754.IncompleteSlots.Policy.credit ws v) :
    1 ≤ (ws.map fun x => portion x.1 v * x.2).sum := by
  have eq : (ws.map fun x => portion x.1 v * x.2).sum =
      (_root_.Uniform2754.IncompleteSlots.Policy.credit ws v : ℚ≥0) / v := by
    clear paid
    induction ws with
    | nil => simp [_root_.Uniform2754.IncompleteSlots.Policy.credit]
    | cons w ws ih =>
      rw [List.map_cons,List.sum_cons,ih]
      simp only [portion,_root_.Uniform2754.IncompleteSlots.Policy.credit,
        List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_min]
      ring
  rw [eq,le_div_iff₀ (by positivity),one_mul]
  exact Nat.cast_le.mpr paid

#print axioms fractionEq
#print axioms fractionQuota
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits

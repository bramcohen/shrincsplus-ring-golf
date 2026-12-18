import Uniform2754ChainCompactEndUnits
namespace Uniform2754.ChainCompact.End
open Uniform2754.Small Short2755.Primary.RootGame.Alias29.Reentry
open ChainBins.Group
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
set_option exponentiation.threshold 100000

def projected (p : Data) (t l : ℕ) (o : Mix.Outcome) :=
  let z := Mix.next origin t l o
  (Mix.rawMass o:ℚ) * p.tail z.k * factor (111/100) z.x z.y z.h z.w

theorem scalar_eq (p : Data) (t l : ℕ) (ht : t ≤ 4) (hl : l ≤ 2) :
    (scalar p t l:ℚ)/100^17 = ((outcomes p 0 (t+l)).map (projected p t l)).sum := by
  have ex (o : Mix.Outcome) (h : o ∈ outcomes p 0 (t+l)) : Mix.debit origin l o ≤ 17 := by
    have e := ((member _ _ _).mp h).1
    simp only [Mix.debit,origin]
    omega
  unfold scalar
  generalize outcomes p 0 (t+l) = os at ex ⊢
  induction os with
  | nil => simp
  | cons o os ih =>
    have e := ex o (List.mem_cons.mpr (Or.inl rfl))
    have rest := ih (fun a h => ex a (List.mem_cons.mpr (Or.inr h)))
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div,rest,
      Mix.spill_value _ _ _ _ _ _ e,Mix.factor_eq origin t l o,projected]

theorem spilled (p : Data) (i t l : ℕ) (ht : t ≤ 4) (hl : l ≤ 2) (h : 4 < t+l) :
    asks p i l t = 4^l * ((outcomes p 0 (t+l)).map (projected p t l)).sum / D (t+l) := by
  have z : (Mix.rowScale (t+l):ℚ) ≠ 0 := by unfold Mix.rowScale; positivity
  have f : (F:ℚ) ≠ 0 := by unfold F; norm_num
  simp only [asks,Mix.unitPrice,charges,h,if_true]
  rw [den_eq (t+l) (by omega),←scalar_eq p t l ht hl]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem waived (p : Data) (i t l : ℕ) (ht : t ≤ 4) (hl : l ≤ 2) (h : 4 < t+l) :
    offers p i t l false =
      (if l=1 then (4:ℚ) else 1) * ((outcomes p 0 (t+l)).map (projected p t l)).sum / D (t+l) := by
  simp only [offers,Bool.false_eq_true,if_false,spilled p i t l ht hl h]
  by_cases e : l=1
  · simp [e,hFee,spikeH]
  · simp only [e,hFee,spikeH,decide_eq_true_eq,if_false,one_mul]
    field_simp

#print axioms waived
end Uniform2754.ChainCompact.End

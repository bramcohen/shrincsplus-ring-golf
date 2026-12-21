import Uniform2754LateWeightedRecipeProof

/-! Exhaust the at most six centered counts, four run lengths and two
flag values at a date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Fast
namespace Recipe
variable {P : Recipe} {A : Factors} {r : Row} {t : ℕ} {D : Table} {prev : F}

theorem growth_ok (tail : D.Tail prev) (gd : D.val.Good)
    (ck : P.checkGrowth r t D prev) (p f : Bool) :
    Growth (phi r t D.val.L) (P.shift r t D).val (fun n => D.val.V n p 0 f) := by
  unfold checkGrowth at ck
  dsimp only at ck
  obtain ⟨cap,all⟩ := (Bool.and_eq_true _ _).mp ck
  constructor
  · intro k hk
    exact (tail p f k hk).trans_le (mul_le_mul_of_nonneg_right
      ((F.le_iff _ _).mp cap) (gd.v _ _ _ _))
  · intro c hc
    have one := List.all_eq_true.mp all p (by cases p <;> simp)
    have two := List.all_eq_true.mp one f (by cases f <;> simp)
    have low := List.all_eq_true.mp two c (List.mem_range.mpr hc)
    rw [F.le_iff,F.val_times,Table.val_avg,Table.val_avg,Table.val_phi] at low
    exact low

theorem pass (gd : D.val.Good) (tail : D.Tail prev)
    (ck : P.check A r t D prev) (C : ℚ) : (P.plan r t D).Pass (A.val C) r t D.val := by
  obtain ⟨grow,all⟩ := (Bool.and_eq_true _ _).mp ck
  refine ⟨P.step_nn,P.ratio_nn,?_,fun k _ p d f => P.cell_nn k p d f,
    growth_ok tail gd grow,?_⟩
  · simp only [plan,shift,F.val_minus,F.val_times,F.val_ofN,Nat.cast_ofNat,Table.val_phi,Table.val]
    exact le_of_eq (by ring)
  intro k hk p d f active
  obtain ⟨hd,nz,fl⟩ := active
  have run : d ≤ allowed r t k p := by
    by_cases e : d = 0
    · omega
    obtain ⟨off,lo,hi⟩ := nz e
    simpa [allowed,off,lo,hi] using hd
  have flags : f ∈ flagLimit r t := by
    cases f
    · unfold flagLimit
      split <;> simp
    · obtain ⟨lo,ne⟩ := fl rfl
      have h : (t%4 != 0) = true := by simpa using ne
      simp [flagLimit,lo,h]
  have a := List.all_eq_true.mp all k (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp a p (by cases p <;> simp)
  have g := List.all_eq_true.mp b d (List.mem_range.mpr (by omega))
  exact P.vertex_ok A r t D (lt_of_lt_of_le zero_lt_one gd.l) (List.all_eq_true.mp g f flags) C

#print axioms pass
end Recipe
end Fast
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

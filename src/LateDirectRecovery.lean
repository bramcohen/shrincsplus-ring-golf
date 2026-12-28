import LateDirectBlock

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

def threshold (u b n C : ℕ) :=
  if b = 10 then C else roundUp n (Packed.upward C (Packed.scale u b n 1))

variable {C u b n : ℕ} {Q Y : Page}

theorem charge_under {x y : ℕ} (i : ℕ) (h : Under C x y) :
    Under (threshold u b n C)
      (roundUp n (i + (if b=10 then 0 else Packed.upward x (Packed.scale u b n 1)) + 12))
      (roundUp n (i + (if b=10 then 0 else Packed.upward y (Packed.scale u b n 1)) + 12)) := by
  by_cases hb : b = 10
  · exact Or.inl (by simp only [if_pos hb,le_refl])
  rcases h with h|h
  · exact Or.inl (charge_le i _ h)
  apply Or.inr
  simp only [threshold,if_neg hb,roundUp,Packed.upward]
  apply Nat.mul_le_mul_left
  apply Nat.div_le_div_right
  apply Nat.add_le_add_right
  exact le_trans (Nat.div_le_div_right (Nat.add_le_add_right h _)) (by omega)

theorem step_under (h : Covered C Q Y) (R : Rates) (I : Page) (hb : b ≠ 0) :
    Covered (threshold u b n C) (step R u b n I Q) (step R u b n I Y) := by
  constructor
  · intro i a w
    simp only [step,Reuse.arg_eq]
    exact charge_under _ ((detail_under h R.fine u b n i a w).add
      (pool_under h R.pool u b n i w.k _ (Or.inl hb)))
  intro i k
  exact charge_under _ (pool_under h R.pool u b n i k 0 (Or.inl hb))

theorem fill_under (h : Covered C Q Y) (S : SparseBound) : Covered C (S.fill Q) (S.fill Y) := by
  constructor
  · intro i a w
    cases e : S.fine i a w with
    | none => simpa [SparseBound.fill,e] using h.1 i a w
    | some v => exact Or.inl (by simp [SparseBound.fill,e])
  intro i k
  cases e : S.pool i k with
  | none => simpa [SparseBound.fill,e] using h.2 i k
  | some v => exact Or.inl (by simp [SparseBound.fill,e])

theorem recovery {T : SparseBound} (ok : T.Matches Q) (R : Rates) (I : Page)
    (S : SparseBound) (hb : b ≠ 0) :
    Covered (threshold u b n C) (S.fill (step R u b n I Q))
      (S.fill (step R u b n I (marked C T))) :=
  fill_under (step_under (marked_ok C ok) R I hb) S

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup

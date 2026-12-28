import LateDirectBankCheck

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup
open _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

def Under (C x y : ℕ) := x ≤ y ∨ C ≤ y

namespace Under
variable {C x y v w : ℕ}

theorem add (a : Under C x y) (b : Under C v w) : Under C (x+v) (y+w) := by
  unfold Under at *
  omega

theorem scale (a : Under C x y) (k : ℕ) : Under C (k*x) (k*y) := by
  rcases a with h|h
  · exact Or.inl (Nat.mul_le_mul_left k h)
  cases k with
  | zero => exact Or.inl (by simp)
  | succ k => exact Or.inr (h.trans (Nat.le_mul_of_pos_left y (by omega)))

theorem sum {f g : ℕ → ℕ} (a : ∀ j, Under C (f j) (g j)) (m : ℕ) :
    Under C (total f m) (total g m) := by
  induction m with
  | zero => exact Or.inl le_rfl
  | succ m ih => rw [total, total]; exact ih.add (a m)

theorem finish (a : Under C x y) (h : y < C) : x ≤ y := Or.resolve_right a (not_le.mpr h)

end Under

def Covered (C : ℕ) (Q Y : Page) :=
  (∀ i a w, Under C (Q.fine i a w) (Y.fine i a w)) ∧
  (∀ i k, Under C (Q.pool i k) (Y.pool i k))

def marked (C : ℕ) (S : SparseBound) :=
  S.fill ⟨fun _ _ _ => C, fun _ _ => C⟩

variable {C : ℕ} {Q Y : Page}

theorem marked_ok (C : ℕ) {S : SparseBound} (ok : S.Matches Q) : Covered C Q (marked C S) := by
  constructor
  · intro i a w
    cases e : S.fine i a w with
    | none => exact Or.inr (by simp [marked, SparseBound.fill, e])
    | some v => exact Or.inl (by simp [marked, SparseBound.fill, e, ok.fine i a w v e])
  intro i k
  cases e : S.pool i k with
  | none => exact Or.inr (by simp [marked, SparseBound.fill, e])
  | some v => exact Or.inl (by simp [marked, SparseBound.fill, e, ok.pool i k v e])

theorem next_under (h : Covered C Q Y) (n b age : ℕ) (w : Window) (j : ℕ)
    (o : Bool) (a s : ℕ) :
    Under C (next n b Q age w j o a s) (next n b Y age w j o a s) := by
  simp only [next]
  split
  · exact h.2 o s
  exact h.1 ..

theorem choose_under {G H : Gain} (h : ∀ o a s, Under C (G o a s) (H o a s))
    (T : Bank.Table) (u b k e l : ℕ) (i : Bool) :
    Under C (choose T u b k e l i G) (choose T u b k e l i H) := by
  unfold choose
  split
  · simp only [product, pair, times_eq]
    apply Under.sum
    intro s
    exact (((h true 0 s).scale _).add ((h true 2 s).scale _)).add
      (((h false 0 s).scale _).add ((h false 2 s).scale _))
  simp only [Reuse.product_eq, dot, times_eq]
  apply Under.sum
  intro s
  have both (a : ℕ) (x y : ℕ) := ((h true a s).scale x).add ((h false a s).scale y)
  exact (both 0 _ _).add ((both 1 _ _).add (both 2 _ _))

theorem detail_under (h : Covered C Q Y) (T : Bank.Table) (u b n : ℕ) (i : Bool)
    (age : ℕ) (w : Window) :
    Under C (detail T u b n Q i age w) (detail T u b n Y i age w) := by
  simp only [detail, triangle, times_eq, Packed.bump, column, Reuse.arg_eq, Reuse.gain_eq]
  apply Under.sum
  intro d
  apply Under.scale
  apply Under.sum
  intro e
  apply Under.scale
  apply Under.scale
  exact choose_under (next_under h n b age w _) T u b w.k e (d-e) i

theorem pool_under (h : Covered C Q Y) (T : Bank.Table) (u b n : ℕ) (i : Bool)
    (k c : ℕ) (hc : b ≠ 0 ∨ n < c) :
    Under C (pool T u b n Q i k c) (pool T u b n Y i k c) := by
  unfold pool
  split
  · rename_i hb
    simp only [tail, if_pos (hc.resolve_left (not_not.mpr hb))]
    exact Or.inl le_rfl
  simp only [merged, times_eq]
  apply Under.sum
  intro d
  split
  · apply Under.scale
    apply Under.sum
    intro s
    exact ((h.2 true s).scale _).add ((h.2 false s).scale _)
  exact Or.inl le_rfl

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup

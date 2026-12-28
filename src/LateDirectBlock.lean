import LateDirectMarker

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup
open _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

def fineRaw (R : Rates) (u b n : ℕ) (Y : Page) (i : Bool) (a : ℕ) (w : Window) :=
  detail R.fine u b n Y i a w + Reuse.arg w.k (fun k => pool R.pool u b n Y i k (cut b n k))

def fineTest (R : Rates) (u b n C : ℕ) (I Y : Page) (i : Bool) (a : ℕ) (w : Window) (v : ℕ) :=
  decide (b = 10 ∨ fineRaw R u b n Y i a w < C) &&
    decide ((step R u b n I Y).fine i a w ≤ v)

def poolTest (R : Rates) (u b n C : ℕ) (I Y : Page) (i : Bool) (k v : ℕ) :=
  decide (b ≠ 0) && decide (b = 10 ∨ pool R.pool u b n Y i k 0 < C) &&
    decide ((step R u b n I Y).pool i k ≤ v)

structure Checked (R : Rates) (u b n C : ℕ) (I : Page) (S T : SparseBound) : Prop where
  fine : ∀ i a w v, S.fine i a w = some v → fineTest R u b n C I (marked C T) i a w v = true
  pool : ∀ i k v, S.pool i k = some v → poolTest R u b n C I (marked C T) i k v = true

theorem checked_ok {R : Rates} {u b n C : ℕ} {I Q : Page} {S T : SparseBound}
    (valid : Valid R) (hu : Width u) (hn : n ≤ 28)
    (tests : Checked R u b n C I S T) (ok : T.Matches Q) :
    S.Bounds n (advance u b n (Direct.deck u b) I Q) := by
  have start := step_ok (b:=b) valid hu hn I Q
  have h := marked_ok C ok
  constructor
  · intro i a w v hw eq
    have t := tests.fine i a w v eq
    simp only [fineTest, Bool.and_eq_true, decide_eq_true_eq] at t
    refine (start.fine i a w hw).trans (le_trans ?_ t.2)
    rcases t.1 with rfl | small
    · simp only [step, if_true, le_refl]
    have usePool : b ≠ 0 ∨ n < cut b n w.k := by unfold cut; split <;> omega
    have raw : Under C (fineRaw R u b n Q i a w) (fineRaw R u b n (marked C T) i a w) := by
      simp only [fineRaw, Reuse.arg_eq]
      exact (detail_under h R.fine u b n i a w).add (pool_under h R.pool u b n i w.k _ usePool)
    exact charge_le _ _ (raw.finish small)
  intro i k v hk eq
  have t := tests.pool i k v eq
  simp only [poolTest, Bool.and_eq_true, decide_eq_true_eq] at t
  refine (start.pool i k hk).trans (le_trans ?_ t.2)
  rcases t.1.2 with rfl | small
  · simp only [step, if_true, le_refl]
  exact charge_le _ _ ((pool_under h R.pool u b n i k 0 (Or.inl t.1.1)).finish small)

theorem block_of_checked {R : Rates} {u b n C : ℕ} {I : ℕ → Page} {X : ℕ → ℕ → SparseBound}
    (valid : Valid R) (hu : Width u) (hn : n ≤ 28)
    (tests : Checked R u b n C (I b) (X u b) (X (sharedWidth u (b+1)) (b+1))) :
    BlockBound n Direct.deck I X u b :=
  fun _ ok => checked_ok valid hu hn tests ok

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup

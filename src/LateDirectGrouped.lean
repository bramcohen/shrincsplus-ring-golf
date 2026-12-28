import LateDirectRecovery
import LateDirectMiddle

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup
open _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

variable {C u b n : ℕ} {Q Y : Page} {R : Rates}

def ResetBound (n : ℕ) (Q : Page) :=
  ∀ age w j, 6 ≤ j → j ≤ 10 → ∀ o t s, s ≤ j →
    Q.fine o 1 ⟨s,j-s,0,Middle.count n age w j,Badges.raise t,0,0⟩ ≤
      (Middle.reset Q j (Middle.count n age w j)).pool o s

def raw (R : Rates) (u b n : ℕ) (Q : Page) (i : Bool) (a : ℕ) (w : Window) :=
  Middle.grouped R.fine R.pool u b n Q i a w + pool R.pool u b n Q i w.k (cut b n w.k)

def jump (R : Rates) (u b n : ℕ) (I Q : Page) : Page where
  fine i a w := roundUp n (I.fine i a w + (if b = 10 then 0 else
    Packed.upward (raw R u b n Q i a w) (Packed.scale u b n 1)) + 12)
  pool := (step R u b n I Q).pool

theorem jump_ok (valid : Valid R) (hu : Width u) (hn : n ≤ 28) (hb : b ≠ 0)
    (tag : ResetBound n Q) (I : Page) :
    PageBelow n (advance u b n (Direct.deck u b) I Q) (jump R u b n I Q) := by
  refine ⟨?_, (step_ok (b:=b) valid hu hn I Q).pool⟩
  intro i a w hw
  have len : (rates u b n a w).length ≤ n := by
    have size (j t m : ℕ) : (Packed.cohort (den u b) j t m).length = m := by
      cases m <;> simp [Packed.cohort]
    unfold rates
    split_ifs <;> simp only [Packed.detail, List.length_append, List.length_replicate, size] <;> omega
  simp only [advance, jump, raw, ← detail_eq hu hn Q i a w hw]
  exact charge_le _ _ (Nat.add_le_add (Middle.detail_le (i:=i) (Q:=Q) hu valid.fine valid.pool hb len (tag a w))
    (pool_le valid.pool hu hn b Q i w.k _ (by omega)))

theorem raw_under (h : Covered C Q Y) (R : Rates) (hb : b ≠ 0) (i : Bool) (a : ℕ) (w : Window) :
    Under C (raw R u b n Q i a w) (raw R u b n Y i a w) := by
  simp only [raw, Middle.grouped]
  refine Under.add (Under.add ?_ ?_) (pool_under h R.pool u b n i w.k _ (Or.inl hb))
  · simp only [triangle, times_eq, Packed.bump, column, Reuse.arg_eq, Reuse.gain_eq]
    apply Under.sum
    intro d
    apply Under.scale
    apply Under.sum
    intro e
    apply Under.scale
    apply Under.scale
    exact choose_under (next_under h n b a w _) R.fine u b w.k e (d-e) i
  simp only [Diagonal.suffix, merged, times_eq, Middle.reset]
  apply Under.sum
  intro d
  split
  · apply Under.scale
    split
    · apply Under.sum
      intro s
      exact ((h.1 true 1 _).scale _).add ((h.1 false 1 _).scale _)
    exact Or.inl le_rfl
  exact Or.inl le_rfl

theorem jump_under (h : Covered C Q Y) (R : Rates) (I : Page) (hb : b ≠ 0) :
    Covered (threshold u b n C) (jump R u b n I Q) (jump R u b n I Y) :=
  ⟨fun i a w => charge_under (u:=u) (n:=n) (b:=b) (I.fine i a w) (raw_under h R hb i a w),
    (step_under (u:=u) (n:=n) h R I hb).2⟩

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup

import LateDirectStep

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset
noncomputable section
set_option maxHeartbeats 2400000

/-- Only the count invariant is needed to compare continuation pages. -/
structure PageBelow (n : ℕ) (P Q : Page) : Prop where
  fine : ∀ i age (w : Window), w.k + w.x + w.y + w.z ≤ n → P.fine i age w ≤ Q.fine i age w
  pool : ∀ i k, k ≤ n → P.pool i k ≤ Q.pool i k

variable {u b n : ℕ} {A : Deck} {P Q : Page}

private theorem next_le (pq : PageBelow n P Q) (age : ℕ) (w : Window) (j : ℕ)
    (hj : j + w.x ≤ n) (o : Bool) (a s : ℕ) (hs : s ≤ j) :
    next n b P age w j o a s ≤ next n b Q age w j o a s := by
  simp only [next]
  split
  · exact pq.pool _ _ (by omega)
  apply pq.fine
  unfold shift
  split_ifs <;> simp [move] <;> omega

private theorem apply_le (ok : Agrees A 28 u b) (k e l : ℕ) (hk : k+e+l ≤ 28)
    (i : Bool) (F G : Gain)
    (h : ∀ o a s, s ≤ k+e+l → F o a s ≤ G o a s) :
    applyPacked A 0 28 k (e+l) i F e ≤ applyPacked A 0 28 k (e+l) i G e := by
  rw [byPacket ok _ _ _ _ _ _ hk, byPacket ok _ _ _ _ _ _ hk]
  unfold applyRow
  refine sum_le_sum fun s hs => sum_le_sum fun a _ => sum_le_sum fun o _ => ?_
  exact Nat.mul_le_mul_left _ (h o a.val s (Nat.le_of_lt_succ (mem_range.mp hs)))

private theorem branch_le (hu : Width u) (k : ℕ) (L : List Packed.Pair) (hl : L.length ≤ n)
    (F G : ℕ → ℕ → ℕ) (le : ∀ e l, e+l ≤ L.length → F e l ≤ G e l) :
    Packed.branch u b n k L F ≤ Packed.branch u b n k L G := by
  simpa only [sum_singleton] using
    (sumBranch (b := b) (k := k) hu hl {()} (fun _ => F) G
      (fun e l h => by simpa only [sum_singleton] using le e l h))

theorem low_mono_page (hu : Width u) (hn : n ≤ 28) (ok : Agrees A 28 u b)
    (pq : PageBelow n P Q) (i : Bool) (age : ℕ) (w : Window)
    (hw : w.k+w.x+w.y+w.z ≤ n) :
    low u b n A P i age w ≤ low u b n A Q i age w := by
  have len : w.k + w.x + (rates u b n age w).length ≤ n := by
    have size (a t m : ℕ) : (Packed.cohort (den u b) a t m).length = m := by
      cases m <;> simp [Packed.cohort]
    unfold rates
    split_ifs <;> simp only [Packed.detail, List.length_append, List.length_replicate, size] <;> omega
  unfold low
  rw [← leftCut, ← leftCut]
  apply branch_le hu _ _ (by omega)
  intro e l hel
  split
  · apply apply_le ok _ _ _ (by omega)
    intro o a s hs
    exact next_le pq age w _ (by omega) o a s (by omega)
  exact le_rfl

theorem high_mono_page (hu : Width u) (hn : n ≤ 28) (ok : Agrees A 28 u b)
    (pq : PageBelow n P Q) (i : Bool) (k c : ℕ) (hk : k ≤ n) :
    high u b n A P i k c ≤ high u b n A Q i k c := by
  have len : k + (Packed.pool u b n k (n-k)).length ≤ n := by
    simp only [Packed.pool, List.length_append, List.length_replicate]
    omega
  unfold high
  rw [← Larger.poolRowsEq, ← Larger.poolRowsEq]
  unfold Larger.fallback
  apply branch_le hu _ _ (by omega)
  intro e l hel
  split
  · exact le_rfl
  apply apply_le ok _ _ _ (by omega)
  intro o a s hs
  exact pq.pool o s (by omega)

private theorem up_mono {x y : ℕ} (d : ℕ) (h : x ≤ y) :
    Packed.upward x d ≤ Packed.upward y d :=
  Nat.div_le_div_right (Nat.add_le_add_right h _)

theorem advance_mono_page (hu : Width u) (hn : n ≤ 28) (ok : Agrees A 28 u b)
    (I : Page) (pq : PageBelow n P Q) :
    PageBelow n (advance u b n A I P) (advance u b n A I Q) := by
  constructor
  · intro i age w hw
    simp only [advance, roundUp]
    apply Nat.mul_le_mul_left
    apply up_mono
    apply Nat.add_le_add_right
    apply Nat.add_le_add_left
    split
    · exact le_rfl
    apply up_mono
    exact Nat.add_le_add (low_mono_page hu hn ok pq i age w hw)
      (high_mono_page hu hn ok pq i w.k _ (by omega))
  intro i k hk
  simp only [advance, roundUp]
  apply Nat.mul_le_mul_left
  apply up_mono
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  split
  · exact le_rfl
  exact up_mono _ (high_mono_page hu hn ok pq i k 0 hk)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat

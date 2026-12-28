import LateDirectPageOrder
import LateDirectDeck

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset
noncomputable section
set_option maxHeartbeats 2400000

def sharedWidth (u b : ℕ) : ℕ := if 2 ≤ b then 16 else u

variable {n u : ℕ} {A : ℕ → Deck} {I : ℕ → Page}

/-- Every block after the opening may use the same width-16 deck. -/
theorem shared_agrees (ok : ∀ b, b ≤ 10 → Agrees (A b) 28 (sharedWidth u b) b) :
    ∀ b, b ≤ 10 → Agrees (A b) 28 u b := by
  intro b hb
  have h := ok b hb
  unfold sharedWidth at h
  split at h
  · exact agrees_of_sixteen u (by assumption) h
  exact h

/-- A supersolution is indexed by block number. Page 11 is irrelevant since
the terminal step has no continuation. -/
def SharedUpper (u n : ℕ) (A : ℕ → Deck) (I X : ℕ → Page) :=
  ∀ b, b ≤ 10 → PageBelow n
    (advance (sharedWidth u b) b n (A b) (I b) (X (b+1))) (X b)

private theorem step_shared {b : ℕ} (hu : Width u) (A : Deck) (I Q : Page) :
    PageBelow n (advance u b n A I Q) (advance (sharedWidth u b) b n A I Q) := by
  unfold sharedWidth
  split
  · rename_i hb
    exact ⟨advance_fine_le_sixteen hu hb A I Q, fun i k _ => advance_pool_le_sixteen hu hb n A I Q i k⟩
  exact ⟨fun _ _ _ _ => le_rfl, fun _ _ _ => le_rfl⟩

private theorem chain {P Q R : Page} (h : PageBelow n P Q) (g : PageBelow n Q R) :
    PageBelow n P R :=
  ⟨fun i age w hw => (h.fine i age w hw).trans (g.fine i age w hw),
   fun i k hk => (h.pool i k hk).trans (g.pool i k hk)⟩

theorem run_le_shared (hu : Width u) (hn : n ≤ 28)
    (ok : ∀ b, b ≤ 10 → Agrees (A b) 28 (sharedWidth u b) b)
    {X : ℕ → Page} (h : SharedUpper u n A I X) (d : ℕ) (hd : d ≤ 10) :
    PageBelow n (run u n A I d) (X (10-d)) := by
  induction d with
  | zero =>
    rw [run]
    have eq : advance u 10 n (A 10) (I 10) zero =
        advance u 10 n (A 10) (I 10) (X 11) := by simp [advance]
    rw [eq]
    exact chain (step_shared hu _ _ _) (h 10 le_rfl)
  | succ d ih =>
    rw [run]
    have next := ih (by omega)
    rw [show 10-d = 10-(d+1)+1 by omega] at next
    exact chain (advance_mono_page hu hn (shared_agrees ok _ (by omega)) _ next)
      (chain (step_shared hu _ _ _) (h _ (by omega)))

theorem result_le_shared (hu : Width u) (hn : n ≤ 28)
    (ok : ∀ b, b ≤ 10 → Agrees (A b) 28 (sharedWidth u b) b)
    {X : ℕ → Page} (h : SharedUpper u n A I X) :
    result u n A I ≤
      ∑ k ∈ range (n+1), n.choose k * (u-1)^(n-k) * (X 0).fine false 3 (origin k) := by
  unfold result
  apply sum_le_sum
  intro k hk
  apply Nat.mul_le_mul_left
  have le := Nat.le_of_lt_succ (mem_range.mp hk)
  exact (run_le_shared hu hn ok h 10 le_rfl).fine false 3 (origin k) (by simpa [origin] using le)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat

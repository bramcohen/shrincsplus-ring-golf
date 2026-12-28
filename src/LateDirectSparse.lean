import LateDirectSharedRun

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset
noncomputable section
set_option maxHeartbeats 2400000

/-- Absence means the checker makes no assertion about that entry. -/
structure SparseBound where
  fine : Bool → ℕ → Window → Option ℕ
  pool : Bool → ℕ → Option ℕ

namespace SparseBound

def fill (s : SparseBound) (P : Page) : Page where
  fine i age w := (s.fine i age w).getD (P.fine i age w)
  pool i k := (s.pool i k).getD (P.pool i k)

structure Matches (s : SparseBound) (P : Page) : Prop where
  fine : ∀ i age w v, s.fine i age w = some v → P.fine i age w = v
  pool : ∀ i k v, s.pool i k = some v → P.pool i k = v

theorem matches_fill (s : SparseBound) (P : Page) : Matches s (s.fill P) := by
  constructor
  · intro i age w v h
    simp [fill, h]
  intro i k v h
  simp [fill, h]

structure Bounds (s : SparseBound) (n : ℕ) (P : Page) : Prop where
  fine : ∀ i age (w : Window) v, w.k+w.x+w.y+w.z ≤ n →
    s.fine i age w = some v → P.fine i age w ≤ v
  pool : ∀ i k v, k ≤ n → s.pool i k = some v → P.pool i k ≤ v

theorem Bounds.fill_le {s : SparseBound} {n : ℕ} {P : Page} (h : s.Bounds n P) :
    PageBelow n P (s.fill P) := by
  constructor
  · intro i age w hw
    cases e : s.fine i age w with
    | none => simp [fill, e]
    | some v => simpa [fill, e] using h.fine i age w v hw e
  intro i k hk
  cases e : s.pool i k with
  | none => simp [fill, e]
  | some v => simpa [fill, e] using h.pool i k v hk e

variable (u n : ℕ) (A : ℕ → Deck) (I : ℕ → Page) (X : ℕ → SparseBound)

/-- Local proof obligation. A successor that is not present may take any value. -/
def Valid :=
  ∀ b, b ≤ 10 → ∀ Q, Matches (X (b+1)) Q →
    Bounds (X b) n (advance (sharedWidth u b) b n (A b) (I b) Q)

private def complete : ℕ → Page
  | 0 => (X 11).fill zero
  | d+1 =>
    let b := 10-d
    (X b).fill (advance (sharedWidth u b) b n (A b) (I b) (complete d))

private theorem complete_matches (d : ℕ) :
    Matches (X (11-d)) (complete u n A I X d) := by
  cases d with
  | zero => exact matches_fill _ _
  | succ d =>
    rw [show 11-(d+1) = 10-d by omega, complete]
    exact matches_fill _ _

theorem extension (h : Valid u n A I X) :
    ∃ Y, SharedUpper u n A I Y ∧ Matches (X 0) (Y 0) := by
  refine ⟨fun b => complete u n A I X (11-b), ?_, complete_matches u n A I X 11⟩
  intro b hb
  have m := complete_matches u n A I X (10-b)
  rw [show 11-(10-b) = b+1 by omega] at m
  change PageBelow n (advance _ _ _ _ _ (complete u n A I X (11-(b+1))))
    (complete u n A I X (11-b))
  rw [show 11-(b+1) = 10-b by omega, show 11-b = 10-b+1 by omega,
      complete]
  simp only [show 10-(10-b) = b by omega]
  exact (h b hb _ m).fill_le

theorem result_le (hu : Width u) (hn : n ≤ 28)
    (ok : ∀ b, b ≤ 10 → Agrees (A b) 28 (sharedWidth u b) b)
    (h : Valid u n A I X) (z : ℕ → ℕ)
    (roots : ∀ k, k ≤ n → (X 0).fine false 3 (origin k) = some (z k)) :
    result u n A I ≤ ∑ k ∈ range (n+1), n.choose k * (u-1)^(n-k) * z k := by
  obtain ⟨Y, bound, origin_match⟩ := extension u n A I X h
  refine (result_le_shared hu hn ok bound).trans ?_
  apply sum_le_sum
  intro k hk
  rw [origin_match.fine _ _ _ _ (roots k (Nat.le_of_lt_succ (mem_range.mp hk)))]

end SparseBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat

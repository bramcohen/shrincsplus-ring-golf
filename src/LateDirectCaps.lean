import LateDirectSparse
import Alias29ContactsDraw

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset
noncomputable section
set_option maxHeartbeats 2400000

/-- D and X are indexed by width, then block. The invoice is common.
X is for a single load. -/
def BlockBound (n : ℕ) (D : ℕ → ℕ → Deck) (I : ℕ → Page)
    (X : ℕ → ℕ → SparseBound) (u b : ℕ) :=
  ∀ Q, (X (sharedWidth u (b+1)) (b+1)).Matches Q →
    (X u b).Bounds n (advance u b n (D u b) (I b) Q)

def sharedDeck (D : ℕ → ℕ → Deck) (u b : ℕ) := D (sharedWidth u b) b

/-- The suffix proof is supplied once. Block 1 of each opening reads
the column for width 16 at block 2. -/
theorem valid_of_blocks {n u : ℕ} {D : ℕ → ℕ → Deck} {I : ℕ → Page}
    {X : ℕ → ℕ → SparseBound}
    (suffix : ∀ b, 2 ≤ b → b ≤ 10 → BlockBound n D I X 16 b)
    (opening : ∀ b, b < 2 → BlockBound n D I X u b) :
    SparseBound.Valid u n (sharedDeck D u) I (fun b => X (sharedWidth u b) b) := by
  intro b hb Q m
  by_cases h : 2 ≤ b
  · have t := suffix b h hb
    unfold BlockBound at t
    simp only [sharedDeck, sharedWidth, if_pos h, if_pos (show 2 ≤ b+1 by omega)] at t m ⊢
    exact t Q m
  have t := opening b (by omega)
  unfold BlockBound at t
  simpa only [sharedDeck, sharedWidth, if_neg h] using t Q m

def RootBound (n u N : ℕ) (S : SparseBound) :=
  ∃ z : ℕ → ℕ, (∀ h, h ≤ n → S.fine false 3 (origin h) = some (z h)) ∧
    (∑ h ∈ range (n+1), n.choose h * (u-1)^(n-h) * z h) ≤ N

/-- The two recurrence inputs to satDirect for every high load.
The invoice comparison to satSheet is separate. -/
def SharedCaps (N : Fin 3 → Fin 28 → ℕ) (D : ℕ → ℕ → Deck) (I : ℕ → ℕ → Page) :=
  ∀ (k : Fin 3) (i : Fin 28), 7 ≤ i.val+1 →
    (∀ b, b ≤ 10 → Agrees (sharedDeck D (Event.width k) b) 28 (Event.width k) b) ∧
    result (Event.width k) (i.val+1) (sharedDeck D (Event.width k)) (I (i.val+1)) ≤ N k i

theorem shared_caps {N : Fin 3 → Fin 28 → ℕ} {D : ℕ → ℕ → Deck} {I : ℕ → ℕ → Page}
    (X : ℕ → ℕ → ℕ → SparseBound)
    (deck : ∀ u, Width u → ∀ b, b ≤ 10 → Agrees (D u b) 28 u b)
    (suffix : ∀ n, 7 ≤ n → n ≤ 28 → ∀ b, 2 ≤ b → b ≤ 10 →
      BlockBound n D (I n) (X n) 16 b)
    (opening : ∀ n, 7 ≤ n → n ≤ 28 → ∀ u, Width u → ∀ b, b < 2 →
      BlockBound n D (I n) (X n) u b)
    (roots : ∀ k (i : Fin 28), 7 ≤ i.val+1 →
      RootBound (i.val+1) (Event.width k) (N k i) (X (i.val+1) (Event.width k) 0)) :
    SharedCaps N D I := by
  intro k i hi
  have hn : i.val+1 ≤ 28 := i.isLt
  have hu := widthOK k
  have ag : ∀ b, b ≤ 10 → Agrees (sharedDeck D (Event.width k) b) 28
      (sharedWidth (Event.width k) b) b := by
    intro b hb
    refine deck _ ?_ b hb
    unfold sharedWidth
    split
    · exact Or.inl rfl
    exact hu
  refine ⟨shared_agrees ag, ?_⟩
  obtain ⟨z, present, total⟩ := roots k i hi
  have valid := valid_of_blocks (suffix _ hi hn) (opening _ hi hn _ hu)
  exact (SparseBound.result_le _ _ _ _ _ hu hn ag valid z present).trans total

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat

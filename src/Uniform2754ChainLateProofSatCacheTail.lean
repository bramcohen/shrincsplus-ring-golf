import Uniform2754ChainLateProofSatQuickPay

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 1600000

/-- The pooled total and the suffix above the fine cutoff are shared by
all rows with the same incoming flag and count. -/
def savedTail (bits totals suffixes : ℕ) : Tail :=
  fun i k c => _root_.Uniform2754.DirectKernel.slice bits ((if i then 32 else 0)+k) (if c = 0 then totals else suffixes)

def Tail.Saved (T : Tail) (R : PoolRates) (V : Page) (u b n : ℕ) :=
  ∀ i, ∀ k ≤ n, T i k 0 = R.tail V u b n i k 0 ∧
    T i k (cut b n k) = clippedTail R V u b n i k (cut b n k)

instance (T : Tail) (R : PoolRates) (V : Page) (u b n : ℕ) :
    Decidable (T.Saved R V u b n) := by unfold Tail.Saved; infer_instance
theorem Tail.covers {T : Tail} {R : PoolRates} {V Q : Page} {u b n : ℕ} {A : Deck}
    (table : T.Saved R V u b n) (ok : R.Valid A n) (full : V.Full n)
    (h : Covers (unitSize n) Q V) (S : Store)
    (i : Bool) (k : ℕ) (hk : k ≤ n) (c : ℕ)
    (want : (c = 0 ∧ S.pool i k ≠ 0) ∨ c = cut b n k) :
    high u b n A Q i k c ≤ T i k c * unitSize n := by
  have eq : T i k c = R.tail V u b n i k c := by
    rcases want with ⟨rfl,_⟩ | rfl
    · exact (table i k hk).1
    rw [(table i k hk).2,clipped_eq]
  rw [eq]
  exact PoolRates.tailLE ok full h u b i k hk c

#print axioms Tail.covers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat

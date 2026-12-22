import Uniform2754ChainLateProofSatStore
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 2000000

def Store.Last (n : ℕ) (S : Store) (I : Page) :=
  (∀ g < S.groups, ∀ j < S.count g,
    let r := S.key g j
    I.fine r.i r.age r.w + 12 ≤ S.amount g j * unitSize n) ∧
  (∀ i k, k ≤ n → S.pool i k ≠ 0 → I.pool i k + 12 ≤ S.pool i k * unitSize n)

theorem lastLE (n charge z : ℕ) (h : charge + 12 ≤ z * unitSize n) :
    roundUp n (charge + 0 + 12) ≤ z * unitSize n := by
  rw [add_zero, roundUp, Nat.mul_comm (unitSize n)]
  exact Nat.mul_le_mul_right _ ((ceilLE (by unfold unitSize; positivity : 0 < unitSize n)).mpr h)

theorem Store.lastOK {n u : ℕ} {S : Store} {I : Page} (A : Deck) (h : S.Last n I) :
    S.Bounded n (advance u 10 n A I zero) := by
  constructor
  · intro g hg j hj
    simp only [advance,if_true]
    exact lastLE n _ _ (h.1 g hg j hj)
  intro i k hk nz
  simp only [advance,if_true]
  exact lastLE n _ _ (h.2 i k hk nz)

abbrev Tail := Bool → ℕ → ℕ → ℕ

def Store.Tests (u b n : ℕ) (S : Store) (I : Page) (tail : Tail) (cost : ℕ → ℕ → ℕ) :=
  let D := Packed.scale u b n 1
  (∀ g < S.groups, ∀ j < S.count g,
    let r := S.key g j
    Packed.upward ((I.fine r.i r.age r.w+12)*D) (unitSize n) +
      (cost g j + tail r.i r.w.k (cut b n r.w.k)) ≤ S.amount g j * D) ∧
  (∀ i k, k ≤ n → S.pool i k ≠ 0 →
    Packed.upward ((I.pool i k+12)*D) (unitSize n) + tail i k 0 ≤ S.pool i k * D)

theorem Store.stepOK {u b n : ℕ} {S : Store} {I Q : Page} {A : Deck}
    {tail : Tail} {cost : ℕ → ℕ → ℕ} (hb : b < 10) (hd : 0 < Packed.scale u b n 1)
    (rows : ∀ g < S.groups, ∀ j < S.count g,
      let r := S.key g j
      r.w.k ≤ n ∧ low u b n A Q r.i r.age r.w ≤ cost g j * unitSize n)
    (suffix : ∀ i k, k ≤ n → ∀ c, (c = 0 ∧ S.pool i k ≠ 0) ∨ c = cut b n k →
      high u b n A Q i k c ≤ tail i k c * unitSize n)
    (test : S.Tests u b n I tail cost) : S.Bounded n (advance u b n A I Q) := by
  constructor
  · intro g hg j hj
    have h := rows g hg j hj
    exact fineLE (by omega) hd h.2 (suffix _ _ h.1 _ (Or.inr rfl)) (test.1 g hg j hj)
  intro i k hk nz
  exact poolLE (by omega) hd (suffix _ _ hk _ (Or.inl ⟨rfl,nz⟩)) (test.2 i k hk nz)

theorem firstTail (u n : ℕ) (A : Deck) (Q : Page) (i : Bool) (k : ℕ) :
    high u 0 n A Q i k (cut 0 n k) = 0 := by
  simp only [high,cut,if_true,Nat.sub_self]

#print axioms Store.lastOK
#print axioms Store.stepOK
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat

import Uniform2754ChainLateProofSatSeed
import Uniform2754ChainLateProofSatRowCheck
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

structure RowKey where
  i : Bool
  age : ℕ
  w : Window
  deriving DecidableEq

structure Store where
  groups : ℕ
  count : ℕ → ℕ
  key : ℕ → ℕ → RowKey
  amount : ℕ → ℕ → ℕ
  locate : RowKey → ℕ × ℕ
  pool : Bool → ℕ → ℕ

/-- The index may be incomplete. The key is checked on every hit. -/
def Store.read (S : Store) (r : RowKey) :=
  let (g,j) := S.locate r
  if g < S.groups ∧ j < S.count g ∧ S.key g j = r then S.amount g j else 0

def Store.page (n : ℕ) (S : Store) : Page :=
  ⟨fun i age w => S.read ⟨i,age,w⟩,fun i k => if k ≤ n then S.pool i k else 0⟩

def Store.Bounded (n : ℕ) (S : Store) (Q : Page) :=
  (∀ g < S.groups, ∀ j < S.count g,
    let r := S.key g j
    Q.fine r.i r.age r.w ≤ S.amount g j * unitSize n) ∧
  (∀ i k, k ≤ n → S.pool i k ≠ 0 → Q.pool i k ≤ S.pool i k * unitSize n)

theorem Store.covers {n : ℕ} {S : Store} {Q : Page} (h : S.Bounded n Q) :
    Covers (unitSize n) Q (S.page n) := by
  constructor
  · intro i age w
    simp only [page,read]
    split
    · rename_i test
      intro _
      have b := h.1 _ test.1 _ test.2.1
      rw [test.2.2] at b
      exact b
    simp
  intro i k
  simp only [page]
  split
  · rename_i le
    exact h.2 i k le
  simp

theorem storeChain (u n : ℕ) (A : ℕ → Deck) (I : ℕ → Page) (S : ℕ → Store)
    (last : (S 10).Bounded n (advance u 10 n (A 10) (I 10) zero))
    (step : ∀ b < 10, ∀ Q, Covers (unitSize n) Q ((S (b+1)).page n) →
      (S b).Bounded n (advance u b n (A b) (I b) Q)) (d : ℕ) (hd : d ≤ 10) :
    Covers (unitSize n) (run u n A I d) ((S (10-d)).page n) := by
  induction d with
  | zero => exact Store.covers last
  | succ d ih =>
    rw [run]
    apply Store.covers
    apply step _ (by omega)
    rw [show 10-(d+1)+1 = 10-d by omega]
    exact ih (by omega)

theorem certified (u n : ℕ) (A : ℕ → Deck) (I : ℕ → Page) (S : ℕ → Store)
    (last : (S 10).Bounded n (advance u 10 n (A 10) (I 10) zero))
    (step : ∀ b < 10, ∀ Q, Covers (unitSize n) Q ((S (b+1)).page n) →
      (S b).Bounded n (advance u b n (A b) (I b) Q))
    (has : ∀ k ≤ n, (S 0).read ⟨false,3,origin k⟩ ≠ 0) :
    result u n A I ≤ (∑ k ∈ range (n+1), n.choose k * (u-1)^(n-k) *
      (S 0).read ⟨false,3,origin k⟩) * unitSize n := by
  apply resultLE u n A I (fun k => (S 0).read ⟨false,3,origin k⟩)
  intro k hk
  exact (storeChain u n A I S last step 10 le_rfl).1 false 3 (origin k) (has k hk)

#print axioms certified
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat

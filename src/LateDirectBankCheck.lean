import LateDirectBankPool
import LateDirectInputs

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup
open Finset _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 2400000

structure Rates where
  fine : Bank.Table
  pool : Bank.Table

structure Valid (R : Rates) : Prop where
  fine : Certified R.fine
  pool : Pooled R.pool

variable {R : Rates} {u b n : ℕ}

def step (R : Rates) (u b n : ℕ) (I Q : Page) : Page where
  fine i age w := roundUp n (I.fine i age w + (if b = 10 then 0 else
    Packed.upward (detail R.fine u b n Q i age w +
      Reuse.arg w.k (fun k => pool R.pool u b n Q i k (cut b n k))) (Packed.scale u b n 1)) + 12)
  pool i k := roundUp n (I.pool i k + (if b = 10 then 0 else
    Packed.upward (pool R.pool u b n Q i k 0) (Packed.scale u b n 1)) + 12)

theorem charge_le {x y : ℕ} (a d : ℕ) (h : x ≤ y) :
    roundUp n (a + (if b = 10 then 0 else Packed.upward x d) + 12) ≤
    roundUp n (a + (if b = 10 then 0 else Packed.upward y d) + 12) := by
  unfold roundUp Packed.upward
  apply Nat.mul_le_mul_left
  apply Nat.div_le_div_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  split
  · exact le_rfl
  exact Nat.div_le_div_right (Nat.add_le_add_right h _)

theorem step_ok (valid : Valid R) (hu : Width u) (hn : n ≤ 28) (I Q : Page) :
    PageBelow n (advance u b n (Direct.deck u b) I Q) (step R u b n I Q) := by
  constructor
  · intro i age w hw
    simp only [advance, step, Reuse.arg_eq, ← detail_eq hu hn Q i age w hw]
    exact charge_le _ _ (Nat.add_le_add (detail_le valid.fine hu b n Q i age w)
      (pool_le valid.pool hu hn b Q i w.k _ (by omega)))
  intro i k hk
  simp only [advance, step]
  exact charge_le _ _ (pool_le valid.pool hu hn b Q i k 0 hk)

def pages (R : Rates) (u n : ℕ) (I : ℕ → Page) : ℕ → Page
  | 0 => zero
  | d+1 =>
    let b := 10-d
    step R (sharedWidth u b) b n (I b) (pages R u n I d)

theorem pages_ok (valid : Valid R) (hu : Width u) (hn : n ≤ 28) (I : ℕ → Page) :
    SharedUpper u n (sharedDeck Direct.deck u) I (fun b => pages R u n I (11-b)) := by
  intro b hb
  have hw : Width (sharedWidth u b) := by
    unfold sharedWidth
    split
    · exact Or.inl rfl
    exact hu
  change PageBelow n (advance _ _ _ _ _ (pages R u n I (11-(b+1)))) (pages R u n I (11-b))
  rw [show 11-(b+1) = 10-b by omega, show 11-b = 10-b+1 by omega, pages,
    show 10-(10-b) = b by omega]
  exact step_ok valid hw hn _ _

def test (R : Rates) (P : Prices) (u n N : ℕ) :=
  let Q := pages R u n (P.invoices n) 11
  decide (total (fun k => n.choose k * (u-1)^(n-k) * Q.fine false 3 (origin k)) (n+1) ≤ N)

theorem verified (valid : Valid R) (P : Prices) {N : Fin 3 → Fin 28 → ℕ}
    (tests : ∀ k (i : Fin 28), 7 ≤ i.val+1 →
      test R P (Event.width k) (i.val+1) (N k i) = true) :
    SharedCaps N Direct.deck P.invoices ∧ ∀ u n,
      Invoices n (P.make (Prices.original u) n) (P.invoices n) := by
  refine ⟨?_, P.invoices_ok⟩
  intro k i hi
  have ag : ∀ b, b ≤ 10 → Agrees (sharedDeck Direct.deck (Event.width k) b) 28
      (sharedWidth (Event.width k) b) b := fun b _ => Direct.agrees _ b
  refine ⟨shared_agrees ag, ?_⟩
  have hn : i.val+1 ≤ 28 := i.isLt
  have hu := widthOK k
  have h := of_decide_eq_true (tests k i hi)
  rw [total_eq] at h
  exact (result_le_shared hu hn ag (pages_ok valid hu hn _)).trans h

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup

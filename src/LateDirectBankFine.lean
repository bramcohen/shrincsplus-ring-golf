import LateDirectBank
import LateDirectMemo

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric
open Finset _root_.Uniform2754.LateProduct.Fast
noncomputable section
namespace Lookup
set_option maxHeartbeats 2400000

def pair (T : Bank.Table) (f k e l : ℕ) (i o : Bool) (G : Gain) (s : ℕ) :=
  times (Bank.read T (Bank.fine f k e l i o 0) s) (G o 0 s) +
  times (Bank.read T (Bank.fine f k e l i o 2) s) (G o 2 s)

def product (T : Bank.Table) (f k e l : ℕ) (i : Bool) (G : Gain) :=
  total (fun s => pair T f k e l i true G s + pair T f k e l i false G s) (k+e+l+1)

/-- A certificate may use any evaluator proved equal to the original rates. -/
def check (T : Bank.Table) (f k e l : ℕ) (i o : Bool) (r : ℕ → ℕ → ℕ) :=
  Bank.check T (Bank.fine f k e l i o 0) (r 0) (k+e+l+1) &&
  Bank.check T (Bank.fine f k e l i o 2) (fun s => r 1 s + r 2 s) (k+e+l+1)

theorem pair_le {T : Bank.Table} {f k e l : ℕ} {i o : Bool} {r : ℕ → ℕ → ℕ}
    {G : Gain} (same : ∀ s, G o 1 s = G o 2 s)
    (ok : check T f k e l i o r = true) (s : ℕ) (hs : s < k+e+l+1) :
    r 0 s * G o 0 s + (r 1 s * G o 1 s + r 2 s * G o 2 s) ≤ pair T f k e l i o G s := by
  rw [check, Bool.and_eq_true] at ok
  rw [same, ← Nat.add_mul, pair, times_eq, times_eq]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Bank.checked ok.1 s hs))
    (Nat.mul_le_mul_right _ (Bank.checked ok.2 s hs))

theorem product_le {T : Bank.Table} {u b f k e l : ℕ} {i : Bool} {G : Gain}
    (same : ∀ o s, G o 1 s = G o 2 s)
    (ok : ∀ o, check T f k e l i o (Direct.rate u b k e l i o) = true) :
    dot u b k e l i G ≤ product T f k e l i G := by
  rw [dot, product, total_eq, total_eq]
  refine sum_le_sum fun s hs => ?_
  simp only [times_eq]
  refine le_trans (le_of_eq ?_) (Nat.add_le_add
    (pair_le (same true) (ok true) s (mem_range.mp hs))
    (pair_le (same false) (ok false) s (mem_range.mp hs)))
  ac_rfl

theorem next_same (n b : ℕ) (Q : Page) (age : ℕ) (w : Window) (j : ℕ) (o : Bool) (s : ℕ) :
    next n b Q age w j o 1 s = next n b Q age w j o 2 s := by
  simp only [next, shift, show Badges.raise 1 = Badges.raise 2 by rfl]

end Lookup
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric

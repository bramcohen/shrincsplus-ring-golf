import LateDirectTermRead
import LateDirectClose

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal
open Ending _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 1900000

def TermValid (F P : Bank.Table) :=
  ∀ f, f < 4 → ∃ r, Correct r f ∧
    ∀ i d, d < 9 → Bank.TermRows.test F P r f i d = true

variable {F P : Bank.Table} {f b n k c : ℕ} {L : List Packed.Pair} {J : TailTable}
  {i : Bool} {V : ℕ → ℕ}

theorem from_tables (v : TermValid F P) (hf : f < 4) (hn : n ≤ 28) (hl : L.length ≤ n)
    (range : ∀ d < c, k+d ≤ n → k < 4 ∧ k+d < 9)
    (same : ∀ d, c ≤ d → k+d ≤ n → ∀ o s, J o (k+d) s = J false (k+d) s)
    (peak : ∀ d, c ≤ d → k+d ≤ n → 9 ≤ k+d → ∀ s ≤ k+d, J false (k+d) s ≤ V (k+d)) :
    terminal 16 b n k L J (sliced f k i) ≤ upperBill F P (6+f) b n k c i L J V := by
  obtain ⟨r,hr,ok⟩ := v f hf
  refine upperBill_le hf hn hl ?_ same ?_ peak
  · intro e l he hk
    have s := range (e+l) he (by omega)
    exact term_fine hf hr (ok i (e+l) (by omega)) s.1 (by omega)
  intro d _ _ h
  exact term_pool hf hr (ok i d (by omega)) h

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal

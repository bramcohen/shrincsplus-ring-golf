import LateDirectBankCertified
import LateDirectBankSumsEq
import LateDirectBankCheck
import LateDirectPool1
import LateDirectPool2
import LateDirectPool3
import LateDirectPool4
import LateDirectPool5

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup
open _root_.Uniform2754.LateProduct.Fast

theorem poolCertified : Pooled Bank.poolTable := by
  intro f hlo hhi
  rw [← test_eq]
  interval_cases f
  · exact Bank.sums1
  · exact Bank.sums2
  · exact Bank.sums3
  · exact Bank.sums4
  · exact Bank.sums5

def tables : Rates := ⟨Bank.detailTable, Bank.poolTable⟩

theorem tables_ok : Valid tables := ⟨fineCertified, poolCertified⟩

theorem tables_verified (P : Prices) {N : Fin 3 → Fin 28 → ℕ}
    (tests : ∀ k (i : Fin 28), 7 ≤ i.val+1 →
      test tables P (Event.width k) (i.val+1) (N k i) = true) :
    SharedCaps N Direct.deck P.invoices ∧ ∀ u n,
      Invoices n (P.make (Prices.original u) n) (P.invoices n) :=
  verified tables_ok P tests

end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup

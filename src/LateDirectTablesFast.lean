import LateDirectPoly29Bridge
import LateDirectTablesFast04
import LateDirectTablesFast5
import LateDirectBankCheck

/-! Drop-in replacement for `LateDirectBankVerified` using the `BoxPoly29` (`C4+.1`)
certificates `tables04_ok` and `tables5_ok` (zero imports of `LateDirectPrefix0..5`,
`LateDirectPool1..5`, `LateDirectBankSums`, `LateDirectBankSumsEq`, or `LateDirectBankCertified`). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup
open _root_.Uniform2754.LateProduct.Fast
open _root_.Uniform2754.LateProduct.Fast.Poly29

theorem fineCertifiedFast : Certified Bank.detailTable :=
  fineCertified_of_checkTables tables04_ok tables5_ok

theorem poolCertifiedFast : Pooled Bank.poolTable :=
  poolCertified_of_checkTables tables04_ok tables5_ok

def tablesFast : Rates := ⟨Bank.detailTable, Bank.poolTable⟩

theorem tables_ok_fast : Valid tablesFast := ⟨fineCertifiedFast, poolCertifiedFast⟩

theorem tables_verified_fast (P : Prices) {N : Fin 3 → Fin 28 → ℕ}
    (tests : ∀ k (i : Fin 28), 7 ≤ i.val + 1 →
      test tablesFast P (Event.width k) (i.val + 1) (N k i) = true) :
    SharedCaps N Direct.deck P.invoices ∧ ∀ u n,
      Invoices n (P.make (Prices.original u) n) (P.invoices n) :=
  verified tables_ok_fast P tests

#print axioms fineCertifiedFast
#print axioms poolCertifiedFast
#print axioms tables_ok_fast
#print axioms tables_verified_fast

end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup

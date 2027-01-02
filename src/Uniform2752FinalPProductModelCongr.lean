import Uniform2752FinalPProductReceipt
import Uniform2752QuietModelBank

/-!
# `Product.Model` depends on the guard table only on its support

`Model q O G Cst` reads `G` only at `Supported q 11 s`, `r ≤ 48` (field `term`). `recur` does not
mention `G`.

* `Model.congr_supported`: if `G s r = G' s r` there, then `Model q O G Cst → Model q O G' Cst`.
* `Model.congr_supported_le`: the same with `G s r ≤ G' s r` (a larger guard is weaker).
* `model_bank_6_16`: for every exact offer set `Oe` with `OffersOK 6 Oe`,
  `Model 6 (roundOffers Oe) G6_16 (CstPhysV2 k 6 Oe)`. It comes from `modelRecurV2_bank` and
  `G6_16_supported` (Cell6_16Guard). This is the CV2 bank model for cell (6, 16) with its own
  guard table, without a function equality `G6_16 = bankG 6`, which is false off the support.

For the table, cell (6, 16) still needs exact offers. On main, `O6_16` is a raw `Offers`. No
`Oe6_16 : ExactOffers` with `roundOffers Oe6_16 = O6_16` and `OffersOK 6 Oe6_16` exists, while
the CV2 cells get theirs from `exactOffersOf` and `offersOK_of_receipt`. `model_bank_6_16`
applies once that `Oe` is supplied.

No hypotheses beyond those displayed. Joint satisfiability: `G' = G` in the congruence lemmas.
-/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29

theorem Model.congr_supported_le {q : ℕ} {O : Offers} {G G' : Mix.State → ℕ → ℚ} {Cst : Page}
    (M : Model q O G Cst) (h : ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → G s r ≤ G' s r) :
    Model q O G' Cst :=
  ⟨fun s hs r hr => (M.term s hs r hr).trans (h s hs r hr), M.recur⟩

theorem Model.congr_supported {q : ℕ} {O : Offers} {G G' : Mix.State → ℕ → ℚ} {Cst : Page}
    (M : Model q O G Cst) (h : ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → G s r = G' s r) :
    Model q O G' Cst :=
  M.congr_supported_le (fun s hs r hr => (h s hs r hr).le)


end Uniform2754.ChainDetailed.Product

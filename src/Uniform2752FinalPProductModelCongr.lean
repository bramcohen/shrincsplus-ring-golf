import Uniform2752FinalPProductReceipt
import Uniform2752QuietModelBank
import Uniform2752FinalPProductCell6_16Guard
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
theorem Model.congr_supported_le {q : ℕ} {O : Offers} {G G' : Mix.State → ℕ → ℚ} {Cst : Page}
  (M : Model q O G Cst) (h : ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → G s r ≤ G' s r) :
  Model q O G' Cst :=
 ⟨fun s hs r hr => (M.term s hs r hr).trans (h s hs r hr), M.recur⟩
#print axioms Model.congr_supported_le
end Uniform2754.ChainDetailed.Product

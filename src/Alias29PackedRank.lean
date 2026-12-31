import Alias29Radix
import Alias29Digits
import Alias29BinMass
namespace Short2755.Primary.RootGame.Alias29.Contacts
open Finset _root_.Alias29.Transform _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
variable {H A R : Type} [Fintype H] [DecidableEq H] [Fintype A] [Fintype R]
variable (d : H → A → Draw) (w : Path) (start : ℕ) (cap : Fin 4 → ℕ) (v : R → ℕ → ℕ)
 (wt : H → A → ℕ) (f : ℕ → ℕ)
def residue (j : H) (z : A) : ℕ :=
 if (d j z).path.site (start+4) = w.site (start+4) then 1 else 0
variable (hd : ∀ j z (i : Fin 4), (d j z).digit (start+i.val) ≤ cap i)
 (hv : ∀ a (i : Fin 4), v a (start+i.val) ≤ cap i)
include hd hv
end
end Short2755.Primary.RootGame.Alias29.Contacts

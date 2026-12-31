import Alias29RowMass
import Alias29BiPack
namespace Short2755.Primary.RootGame.Alias29.Paths
open Contacts Finset _root_.Alias29.Radix
open scoped Classical
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
set_option exponentiation.threshold 3000
def base : ℕ := 2^136
def multi (b f : ℕ) := _root_.Alias29.CDF.acc (fun i => bin (radix b) f i * base^i) 12
def code (b start boost k a c : ℕ) :=
 gridValue b (multi b) (productAt b (base^12) start boost k a c)
variable {H A : Type} [Fintype H] [DecidableEq H] [Fintype A]
variable (d : H → A → Draw) (w : Path) (b : ℕ) (wt : H → A → ℕ)
variable (start boost k a c : ℕ) (e : H ≃ Groups k a c)
 (h : ∀ j, fits d w b wt j (profiles start boost k a c (e j)))
 (hd : ∀ j z (i : Fin 4), (d j z).digit (4*b+i.val) ≤ cap b)
 (hs : start ≤ 4) (hb : boost = 0 ∨ boost = 2) (ht : k+a+c ≤ 6)
include h hd
include hs hb ht
end Short2755.Primary.RootGame.Alias29.Paths

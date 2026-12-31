import Uniform2754CallsRows
import Uniform2754CallsAddress
import Uniform2754Menu
import Alias29Scan
namespace Uniform2754.Calls.Wire
open Alias29.Shortage (Ans Node merkleNodeOf)
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 180000
def packLabel (a : Menu.Label) : Label := ⟨a.1.val + a.2.val * 2^121, by omega⟩
def labelOf (v : Ans) := packLabel (Menu.label v.toFin)
variable {m : ℕ} (hm : m ≤ 2^129)
def route (hm : m ≤ 2^129) (a : Fin m → Ans) : Fin m → Label :=
 if Function.Injective (labelOf ∘ a) then labelOf ∘ a else Fin.castLE hm
theorem route_inj (a : Fin m → Ans) : Function.Injective (route hm a) := by
 unfold route
 split
 · assumption
 · exact Fin.castLE_injective hm
abbrev Column (m n : ℕ) := Fin (n+1) → Fin m → Ans
abbrev Unary (n : ℕ) := Fin n → Label → Ans
abbrev Source (m n : ℕ) := Unary n × (Fin m → Ans)
abbrev sample (hm : m ≤ 2^129) := Rows.draw (route hm)
end
end Uniform2754.Calls.Wire

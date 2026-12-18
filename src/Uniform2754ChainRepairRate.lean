import Uniform2754ChainRepairSource
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
def directLag (d : ℕ) := min 9 (44-d)
def again (d : ℕ) (M : ℚ) := M / 2^(directLag d)

theorem siteLate {m n : ℕ} (h : m ≤ n) (u : n≤44) (l : directLag m ≤ n-m) :
    siteRate (n-m) ≤ 1/(2:ℚ)^(directLag m) := by
  have a : ∀ i : Fin 45,siteRate i.val≤1/(2:ℚ)^(min 9 i.val) := by decide +kernel
  refine (a ⟨n-m,by omega⟩).trans ?_
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (show directLag m ≤ min 9 (n-m) from
    le_min (min_le_left _ _) l)
#print axioms siteLate
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


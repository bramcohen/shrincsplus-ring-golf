import Alias29Bundle01to04
import Alias29Bundle05to07
import Alias29Bundle08to10
import Alias29Bundle11to14
import Alias29Bundle15to17
import Alias29Bundle18to20
import Alias29Bundle21to23
import Alias29Bundle24to26
import Alias29Bundle27to28
namespace Short2755.Primary.RootGame.Alias29.Reentry
set_option maxHeartbeats 5000000
theorem fullBundle (i : Fin 28) :
    SizeBundle (i.val+1) ∧ ∀ k, LiteralProof k i := by
  by_cases h4 : i.val+1 ≤ 4
  · exact cover01to04 i (by omega)
  by_cases h7 : i.val+1 ≤ 7
  · exact cover05to07 i (by omega)
  by_cases h10 : i.val+1 ≤ 10
  · exact cover08to10 i (by omega)
  by_cases h14 : i.val+1 ≤ 14
  · exact cover11to14 i (by omega)
  by_cases h17 : i.val+1 ≤ 17
  · exact cover15to17 i (by omega)
  by_cases h20 : i.val+1 ≤ 20
  · exact cover18to20 i (by omega)
  by_cases h23 : i.val+1 ≤ 23
  · exact cover21to23 i (by omega)
  by_cases h26 : i.val+1 ≤ 26
  · exact cover24to26 i (by omega)
  exact cover27to28 i (by omega)
theorem fullTable : CheckedTable := fun k i => (fullBundle i).2 k
theorem fullSize (i : Fin 28) {u : ℕ} (hu : Width u) : VerifiedSize u (i.val+1) :=
  bundleVerified (fullBundle i).1 hu
#print axioms fullTable
#print axioms fullSize
end Short2755.Primary.RootGame.Alias29.Reentry

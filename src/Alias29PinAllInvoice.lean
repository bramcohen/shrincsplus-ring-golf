import Alias29ContactsEval
import Alias29ContactsPhysical
import Alias29ContactsQuote
import Alias29ContactsEnvelope
import Alias29ContactsMixCounts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open PhysicalRanks FastPairs Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8400
def invoice : ℕ → ℕ → ℕ
 | 0,0 => 0
 | 0,1 => 0
 | 0,2 => 37114784
 | 0,3 => 4209666811824
 | 0,4 => 74020914810300032
 | 1,0 => 2320
 | 1,1 => 141335108
 | 1,2 => 2333184107268
 | 1,3 => 25941706890394892
 | 2,0 => 78740632
 | 2,1 => 811814456340
 | 2,2 => 7106407847173684
 | 3,0 => 215389451032
 | 3,1 => 1646009310146444
 | 4,0 => 341024534783368
 | _,_ => 0
def merged (d m : ℕ) := (invoice d m:ℚ)/(1020:ℚ)^(1+d+m)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial

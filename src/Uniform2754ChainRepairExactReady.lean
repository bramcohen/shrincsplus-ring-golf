import Uniform2754ChainRepairRow700
import Uniform2754ChainRepairRow701
import Uniform2754ChainRepairRow710
import Uniform2754ChainRepairRow702
import Uniform2754ChainRepairRow711
import Uniform2754ChainRepairRow720
import Uniform2754ChainRepairRow703
import Uniform2754ChainRepairRow712
import Uniform2754ChainRepairRow721
import Uniform2754ChainRepairRow730
import Uniform2754ChainRepairRow704
import Uniform2754ChainRepairRow713
import Uniform2754ChainRepairRow722
import Uniform2754ChainRepairRow731
import Uniform2754ChainRepairRow740
import Uniform2754ChainRepairRow800
import Uniform2754ChainRepairRow801
import Uniform2754ChainRepairRow810
import Uniform2754ChainRepairRow802
import Uniform2754ChainRepairRow811
import Uniform2754ChainRepairRow820
import Uniform2754ChainRepairRow803
import Uniform2754ChainRepairRow812
import Uniform2754ChainRepairRow821
import Uniform2754ChainRepairRow830
import Uniform2754ChainRepairRow804
import Uniform2754ChainRepairRow813
import Uniform2754ChainRepairRow822
import Uniform2754ChainRepairRow831
import Uniform2754ChainRepairRow840
import Uniform2754ChainRepairRow805
import Uniform2754ChainRepairRow814
import Uniform2754ChainRepairRow823
import Uniform2754ChainRepairRow832
import Uniform2754ChainRepairRow841
import Uniform2754ChainRepairRow850
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Visits.Data
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false

theorem exact7 (k d : Nat) (h : k+d ≤ 4) :
    VerifyGrid (some 7) k d (2^144) (field (2^144) (stored (some 7) k d)) := by
  apply audit
  change testExact 7 k d = true
  have u : k≤4 := by omega
  have v : d≤4 := by omega
  interval_cases k <;> interval_cases d <;> try omega
  · exact row700
  · exact row701
  · exact row702
  · exact row703
  · exact row704
  · exact row710
  · exact row711
  · exact row712
  · exact row713
  · exact row720
  · exact row721
  · exact row722
  · exact row730
  · exact row731
  · exact row740
#print axioms exact7

theorem exact8 (k d : Nat) (h : k+d ≤ 5) :
    VerifyGrid (some 8) k d (2^144) (field (2^144) (stored (some 8) k d)) := by
  apply audit
  change testExact 8 k d = true
  have u : k≤5 := by omega
  have v : d≤5 := by omega
  interval_cases k <;> interval_cases d <;> try omega
  · exact row800
  · exact row801
  · exact row802
  · exact row803
  · exact row804
  · exact row805
  · exact row810
  · exact row811
  · exact row812
  · exact row813
  · exact row814
  · exact row820
  · exact row821
  · exact row822
  · exact row823
  · exact row830
  · exact row831
  · exact row832
  · exact row840
  · exact row841
  · exact row850
#print axioms exact8
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Visits.Data

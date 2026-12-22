import Uniform2754SmallPanelComplete

namespace Uniform2754.Small.Panel
open ChainCompact
open Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch

set_option maxHeartbeats 3500000
set_option maxRecDepth 28000

theorem rowsCatalog : ChainDetailed.Catalog Page.Rows.blob :=
  catalog shape4 shape5

theorem rowsCertified : ChainDetailed.Certified Page.Rows.blob Page.Dataset.store := by
  apply _root_.Uniform2754.Small.Panel.join supported_all
  intro q u b std
  exact Book.expand (completeLoads pendingPaid q std.1 std.2.1) u b std

#print axioms rowsCatalog
#print axioms rowsCertified
end Uniform2754.Small.Panel

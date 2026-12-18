import Uniform2754ChainCompactFullDaily
import Uniform2754SmallPanelBook
namespace Uniform2754.Small.Panel.Book.P15_32_0
open ChainCompact ChainCompact.Full
set_option maxHeartbeats 160000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 240000
set_option profiler true
set_option Elab.async false
theorem donePage : Daily.page 15 32 0 = true := by decide +kernel
theorem paidPage : page 15 32 0 = true :=
  (page_eq 15 32 0).trans ((Daily.pageEq 15 32 0).symm.trans donePage)
#print axioms paidPage
end Uniform2754.Small.Panel.Book.P15_32_0

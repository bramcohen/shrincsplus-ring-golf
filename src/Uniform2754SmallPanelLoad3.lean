import Uniform2754SmallPanelBook
namespace Uniform2754.Small.Panel.Book
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 240000
set_option profiler true
theorem load3 : complete 3 = true := by decide +kernel
#print axioms load3
end Uniform2754.Small.Panel.Book

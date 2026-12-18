import Uniform2754WorkerPriceTableAll

namespace Uniform2754.PriceTable
set_option maxHeartbeats 6000000
set_option maxRecDepth 200000

theorem booked_ticks :
    (rows.map fun r => (r.sizes.map r.ticks).sum).sum = 3161185 := by decide +kernel

#print axioms booked_ticks
end Uniform2754.PriceTable

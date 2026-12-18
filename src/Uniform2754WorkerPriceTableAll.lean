import Uniform2754WorkerPriceTableSound
import Uniform2754WorkerPriceTableRows0
import Uniform2754WorkerPriceTableRows25
import Uniform2754WorkerPriceTableRows50
import Uniform2754WorkerPriceTableRows75
import Uniform2754WorkerPriceTableRows100
import Uniform2754WorkerPriceTableRows125
import Uniform2754WorkerPriceTableRows150
import Uniform2754WorkerPriceTableRows175
import Uniform2754WorkerPriceTableRows200
import Uniform2754WorkerPriceTableRows225
import Uniform2754WorkerPriceTableRows250
import Uniform2754WorkerPriceTableRows275
import Uniform2754WorkerPriceTableRows300
import Uniform2754WorkerPriceTableRows325
import Uniform2754WorkerPriceTableRows350
import Uniform2754WorkerPriceTableRows375
import Uniform2754WorkerPriceTableRows400
import Uniform2754WorkerPriceTableRows425
import Uniform2754WorkerPriceTableRows450
import Uniform2754WorkerPriceTableRows475
import Uniform2754WorkerPriceTableRows500
import Uniform2754WorkerPriceTableRows525
import Uniform2754WorkerPriceTableRows550
import Uniform2754WorkerPriceTableRows575

namespace Uniform2754.PriceTable

set_option maxRecDepth 200000
set_option maxHeartbeats 6000000

def rows := rows0 ++ rows25 ++ rows50 ++ rows75 ++ rows100 ++ rows125 ++ rows150 ++ rows175 ++ rows200 ++ rows225 ++ rows250 ++ rows275 ++ rows300 ++ rows325 ++ rows350 ++ rows375 ++ rows400 ++ rows425 ++ rows450 ++ rows475 ++ rows500 ++ rows525 ++ rows550 ++ rows575

theorem checked : rows.all check = true := by
  simp only [rows, List.all_append, checked0, checked25, checked50, checked75, checked100, checked125, checked150, checked175, checked200, checked225, checked250, checked275, checked300, checked325, checked350, checked375, checked400, checked425, checked450, checked475, checked500, checked525, checked550, checked575, Bool.and_true]

/-- Every projected cell uses the booked endTicks for its width, load,
    date and size. This compares the archived inputs, without a claim about
    how the physical moments were generated. -/
theorem projected (r : Row) (hr : r ∈ rows) (m : ℕ) (hm : m ∈ r.sizes) :
    price r m ≤ ((r.ticks m : ℚ) - 1) / (1025*1024) :=
  price_le r (List.all_eq_true.mp checked r hr) m hm

theorem cell_count : (rows.map fun r => r.sizes.length).sum = 3261 := by decide +kernel

#print axioms projected
#print axioms cell_count
end Uniform2754.PriceTable

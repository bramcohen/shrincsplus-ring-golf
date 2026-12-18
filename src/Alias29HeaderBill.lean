import Alias29HeaderTickets
import Alias29Mass
namespace Alias29.Header.Price
open Short2755.Primary Short2755.Windows Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.Load
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
set_option exponentiation.threshold 100000

def D := 2048*1020
def guardTop (q : ℕ) :=
  q.choose 1*2320*D^3 + q.choose 2*398525632*D^2 +
  q.choose 3*13860051953680*D + q.choose 4*1020^5*7^4
def guardBot := 1020*D^4
def count (k : ℕ) := if k = 0 then 299520 else if k = 1 then 105984 else 3200
def accTop := 2826625351680 * 2^52 * 255^15 * 16773 * 4002
def term (r : Row) (k q : ℕ) := upper r k q * ticket q k * guardTop q
def column (r : Row) (k : ℕ) :=
  count k * tickets k * ((List.range 99).map (term r k)).sum
def billTop (r : Row) := (column r 0 + column r 1 + column r 2)*2^18*accTop*87*251*10^12
def billBot := 2^360*guardBot*29*2826571050756*2^129*255*250
theorem charge (r : Row) (hr : r ∈ tightTable) : billTop r < 145000*billBot := by
  simp [tightTable] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
end Alias29.Header.Price

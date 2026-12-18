import Uniform2754HighEndpointCovers
import Uniform2754HighEndpointTicks

namespace Uniform2754.PriceTable
open EndCovers EndMarker
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.EndTable

-- Width index 0,1,2 denotes 16,32,64. Dates here are the CSV's t = j+1.
structure Row where
  idx : ℕ
  q : ℕ
  t : ℕ
  targetNum : ℕ
  targetDen : ℕ
  momentDen : ℕ
  moments : List ℕ
  sizes : List ℕ

def Row.width (r : Row) := 16 * 2^r.idx
def Row.target (r : Row) : ℚ := r.targetNum / (r.targetDen : ℚ)
def Row.moment (r : Row) (k : ℕ) : ℚ := (r.moments.getD k 0 : ℕ) / (r.momentDen : ℚ)
def Row.ticks (r : Row) (m : ℕ) := endTicks r.idx r.q (r.t-1) (m-3)

def initScale (u h : ℕ) : ℚ :=
  let L := 2^h
  max 1 (if u*L > 1024 then
    (2048 * ((u*L+2048)/2049 - L/2049) : ℕ) / (↑(L*(u-1)) : ℚ) else 0)

def g (u t : ℕ) : ℚ :=
  ((List.range (46-t)).map fun i => initScale u (t+i)).foldr max 1

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem g_one (i t : ℕ) (hi : i < 3) (ht : 27 ≤ t) (ht' : t ≤ 36) :
    g (16 * 2^i) t = 1 := by
  have h : ∀ a : Fin 3, ∀ b : Fin 10, g (16 * 2^a.val) (27+b.val) = 1 := by decide +kernel
  simpa only [Nat.add_sub_of_le ht] using h ⟨i,hi⟩ ⟨t-27,by omega⟩

def spanDen (r : Row) : ℕ := 2^min 11 (46-r.t)

def mass (r : Row) (m c : ℕ) : ℕ :=
  ((List.range (r.q+1)).map fun k =>
    if min 11 (c+k) = m then coeff c k * r.moments.getD k 0 * markDouble c k else 0).sum

def num (r : Row) (m : ℕ) : ℕ :=
  r.targetNum * (2*r.q) * (1024^2 * mass r m 0 + 1024 * mass r m 1 + mass r m 2)

def den (r : Row) : ℕ := r.targetDen * spanDen r * r.momentDen * 1024^2

def check (r : Row) : Bool :=
  decide (r.idx < 3 ∧ 29 ≤ r.q ∧ r.q ≤ 77 ∧ 27 ≤ r.t ∧ r.t ≤ 36 ∧
    0 < r.targetDen ∧ 0 < r.momentDen ∧ r.moments.length = r.q+1) &&
  r.sizes.all fun m => decide (3 ≤ m ∧ m ≤ 11 ∧ 0 < r.ticks m ∧
    num r m * (1025*1024) ≤ (r.ticks m - 1) * den r)

end Uniform2754.PriceTable

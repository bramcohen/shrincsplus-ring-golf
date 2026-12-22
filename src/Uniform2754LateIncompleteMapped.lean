import Uniform2753GroupedPrice
import Uniform2753ProfileStart
import Uniform2753CoverPacket

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

namespace PacketCounts
open Packed Mixed.Combine

/-- The integer page absorbs the denominator of the degree multipliers. -/
theorem mappedStart (k : Fin 3) {n c r : ℕ} (hc : c < 2) (hn : n ≤ 28)
    (hr : r ≤ n) (v : ℕ → ℕ) (hv : 0 < v r) :
    Mixed.Combine.initial (Event.width k) 8 (Native.last (n:=n) 8 c (Event.width k)
      (fun f => Census.packetQuote k (32+c) (Census.grouped 8 false) f r)) ≤
      ((rootCharge (Event.width k) n 8 (fun _ _ _ _ => n+1)
        (page 8 n (Event.width k) (library 28 8 c)
          (finePage n (32+c) (integerPage n (2^176) v))
          (poolPage n (32+c) (integerPage n (2^176) v))) : ℚ) /
        ((Event.width k:ℚ)^n * Packed.scale (Event.width k) 8 n (2^192))) /
        ((v r:ℚ)/65536) := by
  have bound : GroupBound k 8 n (32+c) (Census.coverClass (32+c)) := by
    intro f p tag h0 h1 h2 d
    exact Census.coverQuote k ⟨by omega,by omega⟩
      (show (8 : Fin 11).val = (32+c)/4 by change 8 = _; omega) f p h0 h1 h2 d
  have major := intMajor (v:=v) hv (by decide : 0 < 2^176) hr _
    (groupMajor (by omega) (by omega) r _ bound)
  refine profileStart (widthOK k) 8 c (by decide) (by omega) hn (32+c) r
    ((v r:ℚ)/65536) (by positivity) (2^192) (by decide)
    (fun _ _ _ _ => n+1) (integerPage n (2^176) v) (intMono n (2^176) v)
    (bucketRate (Census.coverClass (32+c))) ?_ ?_ ?_ ?_
  · intro y hy
    unfold bucketRate Census.coverClass at hy
    split_ifs at hy <;> omega
  · intro y hy
    unfold bucketRate Census.coverClass at hy
    split_ifs at hy <;> omega
  · intro y hy
    unfold bucketRate Census.coverClass at hy
    split_ifs at hy <;> omega
  · have eq (z : ℚ) : z / ((2^192 : ℕ):ℚ) / ((v r:ℚ)/65536) =
        z / ((2^176 : ℕ):ℚ) / (v r:ℚ) := by
      rw [div_div_eq_mul_div]
      push_cast
      ring
    simp only [eq]
    exact major
#print axioms mappedStart
end PacketCounts
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending

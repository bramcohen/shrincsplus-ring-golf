import Uniform2754PairedHighTileKernel
import Uniform2754PairedHighSlices
namespace Alias29.PairLite.Tape.P2Kernel.Tile
open FastRows Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
theorem arrivalEq (u b : ℕ) (B : Rates) (f k d : ℕ) :
  arrival u b B f k d = narrow u b B f k d := by
 have r : ∀ e, sharing registered u b B false true f k 0 0 d e =
   charge registered u b B false true f k 0 0 d e :=
  fun e => sharingEq registered registered_ok u b B false true f k 0 0 d e
 rw [narrow,funext r]
 have gg (g a x y : ℕ) : gain B true g a x y = reducedGain B g := P2.reducedEq B g a x y
 rw [show charge registered u b B false true f k 0 0 d =
     slabPay registered u b k d false (decide (f=2)) (reducedGain B (if f=2 then 1 else f)) by
      funext e; rw [charge,← sharedGain,gg]]
 simp only [arrival,canonEq]
 generalize reducedGain B (if f=2 then 1 else f) = g
 generalize decide (f=2) = i
 by_cases h : capital registered u b k d false i * acc (flat g) (nr k d) < 2^stride k d
 · rw [if_pos (show capital registered u b k d false i * acc (flat g) ((k+d+1)*6) < 2^stride k d from h)]
   congr 1
   funext e
   rw [slabPay,slabCost,if_pos h]
   rfl
 · rw [if_neg (show ¬ capital registered u b k d false i * acc (flat g) ((k+d+1)*6) < 2^stride k d from h)]
variable {u b q D k : ℕ} {B C : Rates} {A : Arrivals}
end Alias29.PairLite.Tape.P2Kernel.Tile

import Uniform2754PairedHighProbe
import Uniform2754PairedHighSpan
import Uniform2754PairedHighS10K9
import Uniform2754PairedHighS10K24
import Uniform2754PairedHighS10K45
namespace Alias29.PairLite.Tape.P2
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000
theorem hitSegment {g : Wide} {z lo n : ℕ}
    (a : P2Kernel.runHit g z lo n 0 = true) (b : P2Kernel.runHit g z lo n 1 = true)
    (c : P2Kernel.runHit g z lo n 2 = true)
    (k f : ℕ) (hl : lo ≤ k) (hr : k < lo+n) (hf : f < 3) :
    g f k = read z f k := by
  have p : P2Kernel.runHit g z lo n f = true := by interval_cases f <;> assumption
  have e := of_decide_eq_true (List.all_eq_true.mp p (k-lo) (List.mem_range.mpr (by omega)))
  rw [Nat.add_sub_of_le hl] at e
  exact e

theorem sameG : P2Kernel.g10 = g10 := by rfl
theorem sameSegment : P2Kernel.segmentG = g10 := by
  rw [P2Kernel.segmentG,P2Kernel.sharedBroadEq]; rfl
theorem remaining10 (k f : ℕ) (hl : 1 ≤ k) (hr : k < 74) (hf : f < 3) :
    P2Kernel.segmentG f k = read z10 f k := by
  by_cases small : k < 3
  · rw [sameSegment,← sameG]
    exact hitSegment (g:=P2Kernel.g10) (z:=z10) (lo:=1) (n:=2)
        P2Kernel.hit1f0 P2Kernel.hit1f1 P2Kernel.hit1f2 k f hl small hf
  by_cases l3 : k < 6
  · exact hitSegment (g:=P2Kernel.segmentG) (z:=P2Kernel.z10) (lo:=3) (n:=3)
      P2Kernel.at3f0 P2Kernel.at3f1 P2Kernel.at3f2 k f (by omega) (by omega) hf
  by_cases l6 : k < 9
  · exact hitSegment (g:=P2Kernel.segmentG) (z:=P2Kernel.z10) (lo:=6) (n:=3)
      P2Kernel.at6f0 P2Kernel.at6f1 P2Kernel.at6f2 k f (by omega) (by omega) hf
  by_cases l9 : k < 14
  · exact hitSegment (g:=P2Kernel.segmentG) (z:=P2Kernel.z10) (lo:=9) (n:=5)
      P2Kernel.s10k9f0 P2Kernel.s10k9f1 P2Kernel.s10k9f2 k f (by omega) (by omega) hf
  by_cases l14 : k < 19
  · exact hitSegment (g:=P2Kernel.segmentG) (z:=P2Kernel.z10) (lo:=14) (n:=5)
      P2Kernel.s10k14f0 P2Kernel.s10k14f1 P2Kernel.s10k14f2 k f (by omega) (by omega) hf
  by_cases l19 : k < 24
  · exact hitSegment (g:=P2Kernel.segmentG) (z:=P2Kernel.z10) (lo:=19) (n:=5)
      P2Kernel.s10k19f0 P2Kernel.s10k19f1 P2Kernel.s10k19f2 k f (by omega) (by omega) hf
  by_cases l24 : k < 31
  · exact hitSegment (g:=P2Kernel.segmentG) (z:=P2Kernel.z10) (lo:=24) (n:=7)
      P2Kernel.s10k24f0 P2Kernel.s10k24f1 P2Kernel.s10k24f2 k f (by omega) (by omega) hf
  by_cases l31 : k < 38
  · exact hitSegment (g:=P2Kernel.segmentG) (z:=P2Kernel.z10) (lo:=31) (n:=7)
      P2Kernel.s10k31f0 P2Kernel.s10k31f1 P2Kernel.s10k31f2 k f (by omega) (by omega) hf
  by_cases l38 : k < 45
  · exact hitSegment (g:=P2Kernel.segmentG) (z:=P2Kernel.z10) (lo:=38) (n:=7)
      P2Kernel.s10k38f0 P2Kernel.s10k38f1 P2Kernel.s10k38f2 k f (by omega) (by omega) hf
  by_cases l45 : k < 55
  · exact hitSegment (g:=P2Kernel.segmentG) (z:=P2Kernel.z10) (lo:=45) (n:=10)
      P2Kernel.s10k45f0 P2Kernel.s10k45f1 P2Kernel.s10k45f2 k f (by omega) (by omega) hf
  by_cases l55 : k < 65
  · exact hitSegment (g:=P2Kernel.segmentG) (z:=P2Kernel.z10) (lo:=55) (n:=10)
      P2Kernel.s10k55f0 P2Kernel.s10k55f1 P2Kernel.s10k55f2 k f (by omega) (by omega) hf
  exact hitSegment (g:=P2Kernel.segmentG) (z:=P2Kernel.z10) (lo:=65) (n:=9)
      P2Kernel.s10k65f0 P2Kernel.s10k65f1 P2Kernel.s10k65f2 k f (by omega) (by omega) hf

theorem complete10 : hits g10 z10 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases first : k < 1
  · rw [g10Eq]
    exact exact0 k f (by omega) first hf
  rw [← sameSegment]
  exact remaining10 k f (by omega) hk hf

def w10 := cached g10 z10
theorem step10 : w10 = wideRoll registered 16 73 1 :=
  (exactCache complete10).trans g10Eq
#print axioms step10
end Alias29.PairLite.Tape.P2

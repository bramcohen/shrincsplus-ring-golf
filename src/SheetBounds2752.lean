import Uniform2754PairedHighDuoSoundPacked2752
import Uniform2754ChainCompactHigh
import Uniform2754PairedHighSplit

namespace Alias29.PairLite.Tape.P2Kernel.Tile
def arrivalsOf (S : Compact.Sheet) : Arrivals :=
  fun f k d => field 416 (S.2.1[k]?.getD 0) (3*d+f)

theorem readSheet (b : Nat) (S : Compact.Sheet) (f k : Nat) :
    Alias29.PairLite.Tape.P2Kernel.read S.2.2 f k =
      Compact.output b S true f k 0 0 0 := by rfl
#print axioms readSheet
end Alias29.PairLite.Tape.P2Kernel.Tile

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open _root_.Alias29.PairLite _root_.Alias29.PairLite.Tape.P2Kernel.Tile

theorem fullSheet (u b q D : Nat) (B : Tape.Rates) (S : Compact.Sheet)
    (hq : 17 ≤ q)
    (h : ∀ k, k < 6 → checkLocal u b q D B (Compact.output b S)
      (arrivalsOf S) k = true)
    (t : ∀ k, k < 6 → ∀ f, f < 3 →
      Mass.checkFast u b B (arrivalsOf S) k f D (q+1-k-D) = true)
    (w : ∀ f, f < 3 → Tape.P2Kernel.runHit
      (Tape.P2Kernel.sharedBroad u b q B) S.2.2 0 (q+1) f = true) :
    StageBound u b q D B (Compact.output b S) := by
  apply stageBound (A := arrivalsOf S) hq S.2.2 (readSheet b S) h
  · intro k hk f hf
    rw [← Mass.fastEq]
    exact t k hk f hf
  exact w
#print axioms fullSheet

theorem pairSheet (u b q D : Nat) (B : Tape.Rates) (S : Compact.Sheet)
    (hq : 17 ≤ q)
    (h : ∀ k, k < 6 → checkPair u b q D B (Compact.output b S)
      (arrivalsOf S) k = true)
    (t : ∀ k, k < 6 → ∀ f, 1 ≤ f → f < 3 →
      Mass.checkFast u b B (arrivalsOf S) k f D (q+1-k-D) = true)
    (w : ∀ f, 1 ≤ f → f < 3 → Tape.P2Kernel.runHit
      (Tape.P2Kernel.sharedBroad u b q B) S.2.2 0 (q+1) f = true) :
    Tape.Duo.Two u b q D B (Compact.output b S) :=
  twoBound (A := arrivalsOf S) hq S.2.2 (readSheet b S) h t w
#print axioms pairSheet
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank

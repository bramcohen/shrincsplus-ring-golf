import Uniform2754OrderedGapFastPack
import Uniform2754OrderedGapBandFinish
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}


namespace Band
open Replay

def fastData (b : Band) (n u a m : ℕ) (w : Paired.Window) :=
  fastDot 104 104 b.packed (fun z =>
    let t := b.atZ w z
    Nat.shiftLeft (headTable (den u a) (num u a) (Arrival.unit u a) (n-t.k-t.x-t.y-t.z)
      (t.z-Arrival.bit t.tz) (Arrival.bit t.ty+Arrival.bit t.tz) b.size m) (Nat.mul 256 z))
    b.size

def cachedLane (u a k ny : ℕ) (i : Bool) (m p : ℕ) :=
  keyed k fun K => keyed ny fun Y => keyed i.toNat fun I => keyed m fun M =>
    keyed p fun J => fastPack 256 (Book.item u a K Y (decide (I=1)) M J) (Book.offset K M)

def fastForward (b : Band) (n u a m : ℕ) (w : Paired.Window) (i : Bool) :=
  fastDot 192 (Nat.mul 256 b.size) (reduce b.size (b.fastData n u a m w))
    (cachedLane u a w.k (fresh w) i m) m

def cachedPair (u a k ny : ℕ) (i : Bool) (s m j p : ℕ) :=
  keyed k fun K => keyed ny fun Y => keyed i.toNat fun I => keyed s fun S =>
    keyed m fun M => keyed j fun J => keyed p fun P =>
      pairRow S M P (Book.early u a K Y (decide (I=1)) J)

def fastEarly (b : Band) (n u a m : ℕ) (w : Paired.Window) (i : Bool) (j : ℕ) :=
  fastDot (Nat.mul 256 b.size) (Nat.mul 256 b.size) (b.fastData n u a m w)
    (cachedPair u a w.k (fresh w) i b.size m j) m

theorem fastData_eq (b : Band) (n u a m : ℕ) (w : Paired.Window) :
    b.fastData n u a m w = b.dataWord n u a m w := by
  simp only [fastData,fastDot_eq,headTable_eq]
  rfl

theorem fastForward_eq (b : Band) (n u a m : ℕ) (w : Paired.Window) (i : Bool) :
    b.fastForward n u a m w i = b.forwardWord n u a m w i := by
  rw [fastForward,fastData_eq,fastDot_eq]
  unfold forwardWord send
  congr 1
  funext p
  simp only [cachedLane,keyed_eq,fastPack_eq]
  cases i <;> rfl

theorem fastEarly_eq (b : Band) (n u a m : ℕ) (w : Paired.Window) (i : Bool) (j : ℕ) :
    b.fastEarly n u a m w i j = b.earlyWord n u a m w i j := by
  rw [fastEarly,fastData_eq,fastDot_eq]
  cases i <;> rfl

#print axioms fastForward_eq
#print axioms fastEarly_eq
end Band

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward

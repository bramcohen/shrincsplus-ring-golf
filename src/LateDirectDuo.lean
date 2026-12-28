import LateDirectChannelRead
import LateDirectMidGrid

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup.Twin
open _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 2800000

def combined (F P : Bank.Table) (u b n bits B R Z U : ℕ) (Q : Page) (a : ℕ) (w : Window) :=
  let D := den u b
  let A := 16*Paths.radix b
  let f := Bank.index u b
  Bank.Run.low D A n w.k (6-w.k) bits Z
    (Bank.Run.inner F B R f w.k (continuation n b Q a w)) +
  Bank.Run.middle D A n w.k bits U
    (Bank.Run.outer P B R f w.k (fun d => (fallback n Q a w d).pool))

def budget (u b n bits B : ℕ) :=
  let D := den u b
  let A := 16*Paths.radix b
  Bank.Run.budget D A n bits B + Bank.Run.midBudget D A n bits B

structure Input (L : List Packed.Pair) (n k bits Z U : ℕ) : Prop where
  length : L.length ≤ n
  cap : Packed.value L 1 1 < 2^bits
  low : Z = Packed.value L ((2^bits)^(6-k+1)) ((2^bits)^(6-k))
  limit : Packed.value (Diagonal.lift L) 1 0 < 2^bits
  middle : U = Packed.value (Diagonal.lift L) (2^bits) 0

variable {u b n bits C B R Z U a : ℕ} {w : Window}

theorem both (F P : Bank.Table) (Q : Page) (h : C ≤ B) (hb : b ≠ 0)
    (hd : 0 < den u b) (ha : 0 < 16*Paths.radix b)
    (ok : Input (rates u b n a w) n w.k bits Z U) :
    Twin C R (budget u b n bits B) (combined F P u b n bits B R Z U Q a w)
      (Middle.grouped F P u b n Q false a w) (Middle.grouped F P u b n Q true a w) := by
  let f := Bank.index u b
  let L := rates u b n a w
  let G := fallback n Q a w
  have l := low (k:=w.k) (C:=C) (B:=B) (R:=R) L ok.length ok.cap ok.low hd ha
    (Bank.Run.inner F B R f w.k (continuation n b Q a w))
    (column F u b n Q false a w) (column F u b n Q true a w)
    (fun _ _ dm _ ed => inner F h hb u n Q a w dm ed)
  have r := middle (k:=w.k) (C:=C) (B:=B) (R:=R) L ok.length ok.limit ok.middle hd ha
    (Bank.Run.outer P B R f w.k (fun d => (G d).pool))
    (fun d => merged P f w.k d false (G d))
    (fun d => merged P f w.k d true (G d))
    (fun d _ _ _ => outer P h f w.k d G)
  exact l.add r

theorem part (F P : Bank.Table) (Q : Page) (h : C ≤ B) (hb : b ≠ 0)
    (hd : 0 < den u b) (ha : 0 < 16*Paths.radix b)
    (ok : Input (rates u b n a w) n w.k bits Z U)
    (small : budget u b n bits B < R) (i : Bool) :
    Under C (Middle.grouped F P u b n Q i a w)
      (let z := combined F P u b n bits B R Z U Q a w
       if i then z/R else z%R) := by
  have p := (both F P Q h hb hd ha ok).split small
  cases i
  · exact p.1
  exact p.2

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup.Twin

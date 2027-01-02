import Uniform2754PairedHighMass0
import Uniform2754PairedHighMass1
import Uniform2754PairedHighMass2
import Uniform2754PairedHighMass3
import Uniform2754PairedHighTileSound
import Uniform2754PairedHighStage

namespace Alias29.PairLite.Tape.P2Kernel.Tile.Mass
open FastRows Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 52000
theorem checked (t d : ℕ) (i : Bool) (dlo : 13 ≤ d) (dhi : d ≤ 44) (lt : t < 4) :
    readBase t d i = base t d i := by
  have h : test t i = true := by
    interval_cases t <;> cases i
    · exact test0a
    · exact test0b
    · exact test1a
    · exact test1b
    · exact test2a
    · exact test2b
    · exact test3a
    · exact test3b
  have e := of_decide_eq_true (List.all_eq_true.mp h (d-13) (List.mem_range.mpr (by omega)))
  rw [Nat.add_sub_of_le dlo] at e
  exact e

theorem keyAtOne (u b k d e : ℕ) (i : Bool) (hd : 13 ≤ d) :
    key registered u b k d e false i 1 =
      (radix b^(k+d+1)*16^k) * term (starts u b) d i e := by
  rw [key,if_pos (by omega : 7 ≤ k+d)]
  simp only [fullEntry,Bare.run,term,one_pow,one_mul]
  norm_num
  ring

theorem exact (u b k d : ℕ) (i : Bool) : mass u b k d i = capital registered u b k d false i := by
  rw [mass]
  split
  · rename_i h
    rw [checked _ _ _ h.1 h.2.1 h.2.2,capital,base,seriesAcc,seriesAcc,mul_sum]
    apply sum_congr rfl
    intro e _
    exact (keyAtOne _ _ _ _ _ _ h.1).symm
  rfl

theorem fastEq (u b : ℕ) (B : Rates) (A : Arrivals) (k f lo n : ℕ) :
    checkFast u b B A k f lo n = checkCheap u b B A k f lo n 13 := by
  have h (d : ℕ) : quick u b B f k d = quickTail u b B f k d 13 := by
    simp only [quick,upperFast,exact,quickTail,upper]
  simp only [checkFast,checkCheap,h]

theorem toC {u b q D : ℕ} {B C : Rates} {A : Arrivals} {k n : ℕ}
    (h : QK3 u b q D B C A k n) : QKC3 u b q D B C A k n :=
  ⟨by rw [← fastEq]; exact h.1, by rw [← fastEq]; exact h.2.1,
   by rw [← fastEq]; exact h.2.2.1, h.2.2.2⟩
#print axioms fastEq
end Alias29.PairLite.Tape.P2Kernel.Tile.Mass
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open _root_.Alias29.PairLite _root_.Alias29.PairLite.Tape.P2Kernel.Tile
theorem stageBoundQKC {u b q D : ℕ} {B C : Tape.Rates} {A : Arrivals} {Z : ℕ}
    (readEq : ∀ f k, Tape.P2Kernel.read Z f k = C true f k 0 0 0)
    (h0 : Mass.QKC3 u b q D B C A 0 (q+1-0-D))
    (h1 : Mass.QKC3 u b q D B C A 1 (q+1-1-D))
    (h2 : Mass.QKC3 u b q D B C A 2 (q+1-2-D))
    (h3 : Mass.QKC3 u b q D B C A 3 (q+1-3-D))
    (h4 : Mass.QKC3 u b q D B C A 4 (q+1-4-D))
    (h5 : Mass.QKC3 u b q D B C A 5 (q+1-5-D))
    (hw : Mass.QW3 u b q B Z) (hq : 17 ≤ q := by decide) : StageBound u b q D B C := by
  apply stageBound (A:=A) hq Z readEq
  · intro k hk; interval_cases k
    · exact h0.2.2.2
    · exact h1.2.2.2
    · exact h2.2.2.2
    · exact h3.2.2.2
    · exact h4.2.2.2
    · exact h5.2.2.2
  · intro k hk f hf; interval_cases k <;> interval_cases f
    · exact h0.1
    · exact h0.2.1
    · exact h0.2.2.1
    · exact h1.1
    · exact h1.2.1
    · exact h1.2.2.1
    · exact h2.1
    · exact h2.2.1
    · exact h2.2.2.1
    · exact h3.1
    · exact h3.2.1
    · exact h3.2.2.1
    · exact h4.1
    · exact h4.2.1
    · exact h4.2.2.1
    · exact h5.1
    · exact h5.2.1
    · exact h5.2.2.1
  · intro f hf; interval_cases f
    · exact hw.1
    · exact hw.2.1
    · exact hw.2.2
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank

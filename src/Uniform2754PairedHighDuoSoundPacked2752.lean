import Uniform2754PairedHighDuoPacked2752
import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighMassSound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.PairLite _root_.Alias29.PairLite.Tape.P2Kernel.Tile
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 44000

variable {u b q D k cutoff : ℕ} {B C : Tape.Rates} {A : Arrivals}
theorem twoVerified (t : ∀ f, 1 ≤ f → f < 3 → checkCheap u b B A k f D (q+1-k-D) cutoff = true)
    (h : checkPair u b q D B C A k = true) (hk : k+12 ≤ q)
    (f x y z : ℕ) (hl : 1 ≤ f) (hf : f < 3) (hx : x < 9)
    (hy : y < if b ≤ 1 then 1 else 9) (hz : z < if b ≤ 2 then 1 else 9) :
    Tape.joined registered u b q D B f k x y z ≤ C false f k x y z := by
  have a := List.all_eq_true.mp h x (List.mem_range.mpr hx)
  have r := List.all_eq_true.mp a f (by simp; omega)
  have s := List.all_eq_true.mp r y (List.mem_range.mpr hy)
  have e := of_decide_eq_true (List.all_eq_true.mp s z (List.mem_range.mpr hz))
  have n : 8 ≤ q-k-Tape.size x := by have := (tileClass x hx).1.1; omega
  simp only [cell,Tape.canonEq,Tape.memoEq] at e
  refine le_trans ?_ e
  simp only [Tape.joined,Tape.canonEq]
  apply composeUpper _ _ _ _ _ _ _ _ _ (by split at hy <;> omega) (by split at hz <;> omega) n
  intro d
  split
  · rename_i p
    have l := of_decide_eq_true
      (List.all_eq_true.mp (t f hl hf) (d-D) (List.mem_range.mpr (by omega)))
    rw [Nat.add_sub_of_le p.1,quickTail] at l
    refine le_trans ?_ l
    split
    · rw [Tape.P2Kernel.Tile.arrivalEq]; exact le_rfl
    exact upperBound _ _ _ _ _ _
  exact le_rfl

theorem twoBound (hq : 17 ≤ q) (Z : ℕ)
    (readEq : ∀ f k, Tape.P2Kernel.read Z f k = C true f k 0 0 0)
    (inside : ∀ k, k < 6 → checkPair u b q D B C A k = true)
    (tails : ∀ k, k < 6 → ∀ f, 1 ≤ f → f < 3 → Mass.checkFast u b B A k f D (q+1-k-D) = true)
    (wide : ∀ f, 1 ≤ f → f < 3 → Tape.P2Kernel.runHit (Tape.P2Kernel.sharedBroad u b q B) Z 0 (q+1) f = true) :
    Tape.Duo.Two u b q D B C := by
  constructor
  · intro f k x y z hl hf hk hx hy hz
    have t := tails k hk
    simp only [Mass.fastEq] at t
    exact twoVerified t (inside k hk) (by omega) f x y z hl hf hx hy hz
  intro f k hl hf hk
  have a := of_decide_eq_true (List.all_eq_true.mp (wide f hl hf) k (List.mem_range.mpr (by omega)))
  rw [Nat.zero_add,readEq,Tape.P2Kernel.sharedBroadEq] at a
  exact le_of_eq a
theorem twoBoundQK {u b q D : ℕ} {B C : Tape.Rates} {A : Arrivals} {Z : ℕ}
    (readEq : ∀ f k, Tape.P2Kernel.read Z f k = C true f k 0 0 0)
    (h0 : QK2 u b q D B C A 0 (q+1-0-D))
    (h1 : QK2 u b q D B C A 1 (q+1-1-D))
    (h2 : QK2 u b q D B C A 2 (q+1-2-D))
    (h3 : QK2 u b q D B C A 3 (q+1-3-D))
    (h4 : QK2 u b q D B C A 4 (q+1-4-D))
    (h5 : QK2 u b q D B C A 5 (q+1-5-D))
    (hw : Mass.QW2 u b q B Z) (hq : 17 ≤ q := by decide) : Tape.Duo.Two u b q D B C := by
  apply twoBound (A:=A) hq Z readEq
  · intro k hk; interval_cases k
    · exact h0.2.2
    · exact h1.2.2
    · exact h2.2.2
    · exact h3.2.2
    · exact h4.2.2
    · exact h5.2.2
  · intro k hk f hl hf; interval_cases k <;> interval_cases f
    · exact h0.1
    · exact h0.2.1
    · exact h1.1
    · exact h1.2.1
    · exact h2.1
    · exact h2.2.1
    · exact h3.1
    · exact h3.2.1
    · exact h4.1
    · exact h4.2.1
    · exact h5.1
    · exact h5.2.1
  · intro f hl hf; interval_cases f
    · exact hw.1
    · exact hw.2
#print axioms twoVerified
#print axioms twoBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank

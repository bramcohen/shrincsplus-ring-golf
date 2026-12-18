import Uniform2754PairedHighCapTile
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.PairLite _root_.Alias29.PairLite.Tape.P2Kernel.Tile
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 44000

structure StageBound (u b q D : ℕ) (B C : Tape.Rates) : Prop where
  interior : ∀ f k x y z, f < 3 → k < 6 → x < 9 →
      y < (if b ≤ 1 then 1 else 9) → z < (if b ≤ 2 then 1 else 9) →
      Tape.joined registered u b q D B f k x y z ≤ C false f k x y z
  broad : ∀ f k, f < 3 → k ≤ q → Tape.P2.fastBroad u b q B f k ≤ C true f k 0 0 0

variable {u b q D : ℕ} {B C : Tape.Rates} {A : Arrivals}
theorem stageBound (hq : 17 ≤ q) (Z : ℕ)
    (readEq : ∀ f k, Tape.P2Kernel.read Z f k = C true f k 0 0 0)
    (inside : ∀ k, k < 6 → checkLocal u b q D B C A k = true)
    (tails : ∀ k, k < 6 → ∀ f, f < 3 → checkCheap u b B A k f D (q+1-k-D) 13 = true)
    (wide : ∀ f, f < 3 → Tape.P2Kernel.runHit (Tape.P2Kernel.sharedBroad u b q B) Z 0 (q+1) f = true) :
    StageBound u b q D B C := by
  constructor
  · intro f k x y z hf hk hx hy hz
    exact capVerified (tails k hk) (inside k hk) (by omega) f x y z hf hx hy hz
  intro f k hf hk
  have a := of_decide_eq_true (List.all_eq_true.mp (wide f hf) k (List.mem_range.mpr (by omega)))
  rw [Nat.zero_add,readEq,Tape.P2Kernel.sharedBroadEq] at a
  exact le_of_eq a

theorem byStages {R : ℕ → Tape.Rates}
    (terminal : R 11 = Tape.finish q)
    (initial : R 0 = Tape.step registered u 0 q D (R 1))
    (h : ∀ b, 0 < b → b < 11 → StageBound (Integer.firstWidth u b) b q D (R (b+1)) (R b)) :
    CommonSlices u q D R :=
  ⟨terminal,initial,fun b p l => (h b p l).interior,fun b p l => (h b p l).broad⟩
#print axioms stageBound
#print axioms byStages
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank

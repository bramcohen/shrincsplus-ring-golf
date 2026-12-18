import Uniform2754ChainRepairLastPair
import Uniform2754ChainRepairLateBlock
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
namespace Visits
open _root_.Uniform2754.Transition (centeredMenu arrivalMenu byRuns byVisits many bucket
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

def quote (c : ℕ) (X : Fare) (k h : ℕ) :=
  ∑ d∈range (h+1),(h.choose d:ℚ) * chart 8 c (asAsk X) (k+h) k d

theorem quoteBound (j : Fin 11) (e : j=9 ∨ j=10) (c : ℕ)
    (X Y : Fare) (k h : ℕ)
    (L : ∀ i l,i+l≤k+h → ∀ a≤4,X i l a ≤ Y i l a) :
    kernel j X k h ≤ quote c Y k h := by
  apply sum_le_sum
  intro d hd
  simp only [mem_range] at hd
  rw [lateEq j e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply topUp
  intro i hi M
  unfold asAsk
  exact L _ _ (by omega) _ (by simpa using card_le_univ M)

theorem terminal (n c : ℕ) (B : Fare) (E : ℕ → ℕ → ℚ)
    (last : ∀ k h,k+h≤n → ∀ m≤4,quote c (fun i l r => endFare i l (m+r)) k h ≤ B k h m)
    (first : ∀ k h,k+h≤n → quote c B k h ≤ E k h ∧ 0≤E k h) :
    correct n E := by
  intro k h z
  rw [twoKernels]
  refine ⟨le_trans (quoteBound 9 (.inl rfl) c firstFare B k h ?_) (first k h z).1,(first k h z).2⟩
  intro i l w m g
  exact (quoteBound 10 (.inr rfl) c _ _ i l
    (fun _ _ _ _ _ => le_rfl)).trans (last i l (le_trans w z) m g)
#print axioms terminal

end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


import Uniform2754OrdinaryHistoryProbeTrie
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Compare
def Offered (j : ℕ) (k : Fin 3) (r : Ticket) (n : ℕ) (p : ℚ) :=
  ∃ (d : ℕ) (A B T : Type) (_ : Fintype A) (_ : Fintype B)
    (report : Ticket → Trace A B d) (fee : Data A B d n → ℚ)
    (M : Machine A B T) (t : T) (R : Ratio (trie report) M),
    (∀ x,0 ≤ fee x) ∧ (∀ a : Bucket n,deepAt j k n a r → 1 ≤ fee (report ∘ a)) ∧
    R.live d [] t ∧ R.bound d [] t ^ n * total M t fee ≤ p

variable {j n : ℕ} {k : Fin 3}
theorem localUpper {r : Ticket} {p : ℚ} (w : Offered j k r n p) :
    avg (fun a : Bucket n => Masks.ind (deepAt j k n a r)) ≤ p := by
  obtain ⟨d,A,B,T,fa,fb,f,g,M,t,R,pos,support,h,price⟩ := w
  refine le_trans ?_ ((R.total h g pos).trans price)
  rw [←trieCost]
  apply avgMono
  intro x
  unfold Masks.ind
  split
  · exact support x (by assumption)
  exact pos _

theorem ordinaryUpper (p : Ticket → ℚ) (w : ∀ r,Offered j k r n (p r)) :
    occurrenceCost (deepAt j) k n ≤ Load.unitCap k * avg p := by
  rw [occurrenceCost,avgTimes,Paired.swapAvg]
  exact mul_le_mul_of_nonneg_left (avgMono fun x => localUpper (w x)) (Load.capPos k)

#print axioms ordinaryUpper
end Compare
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

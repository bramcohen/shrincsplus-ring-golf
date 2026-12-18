import Uniform2754OrdinaryHistoryProbeHidden
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Compare
variable {A B S T E : Type} [Fintype A] [Fintype B] [Fintype S] [Fintype T] [Fintype E]
variable {K : Hidden A B S} {H : Hidden A B T} {d n : ℕ}
variable (F : Mixture K H) (s : S)
def Mixture.bill (x : Trace A B d) := ∑ t,F.basis d s t * H.score t (List.ofFn x.1) x.2

def expense (p : Trace A B d → ℚ) (g : Data A B d n → ℚ) :=
  ∑ x,g x * ∏ i,p (x i)

theorem Mixture.charge {k : Fin 3} {j : ℕ} {r : Ticket}
    (f : Ticket → Trace A B d) (g : Data A B d n → ℚ)
    (nonneg : ∀ x,0 ≤ g x)
    (support : ∀ a : Bucket n,deepAt j k n a r → 1 ≤ g (f ∘ a))
    (law : ∀ x : Trace A B d,freq f x ≤ K.score s (List.ofFn x.1) x.2) :
    avg (fun a : Bucket n => Masks.ind (deepAt j k n a r)) ≤ expense (F.bill s) g := by
  have e : avg (fun a : Bucket n => Masks.ind (deepAt j k n a r)) ≤
      avg (fun a : Bucket n => g (f ∘ a)) := by
    apply avgMono
    intro a
    unfold Masks.ind
    split
    · exact support a (by assumption)
    exact nonneg _
  rw [trieCost,total] at e
  refine e.trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (nonneg x))
  apply prod_le_prod
  · intro i _
    exact Machine.positive _ _ _ _
  intro i _
  change read (trie f) [] (x i) ≤ _
  rw [trieRead]
  exact (law _).trans (by simpa only [Mixture.bill,List.length_ofFn] using F.bound s (List.ofFn (x i).1) (x i).2)

theorem expenseSeries (p : Trace A B d → ℚ) (w : E → ℚ) (g : E → Trace A B d → ℚ) (n : ℕ) :
    expense p (series (n:=n) w g) = ∑ z,w z * (∑ x,g z x * p x)^n := by
  unfold expense series
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  have e := Fintype.prod_sum (fun (_ : Fin n) (x : Trace A B d) => g z x * p x)
  rw [prod_const,card_univ,Fintype.card_fin] at e
  rw [e,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib,mul_assoc]

#print axioms Mixture.charge
#print axioms expenseSeries
end Compare
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

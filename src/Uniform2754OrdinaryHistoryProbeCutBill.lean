import Uniform2754OrdinaryHistoryProbeCut
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Middle
variable {A B X Y H : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype H]
    [DecidableEq H] {k : Fin 3} {j n : ℕ} {r : Ticket}
variable (U : X → H → ℚ) (V : Y → H → ℚ)
variable (w : A → ℚ) (v : B → ℚ) (f : A → X → ℚ) (g : B → Y → ℚ)

theorem upper (encode : Ticket → X × Y)
    (dominates : ∀ p,freq encode p ≤ outer U V p)
    (pos : ∀ x : Fin n → X × Y,0 ≤ price w v f g x)
    (passed : ∀ a : Bucket n,deepAt j k n a r → 1 ≤ price w v f g (encode ∘ a)) :
    avg (fun a : Bucket n => Masks.ind (deepAt j k n a r)) ≤
      combine w v (linear U f) (linear V g) n := by
  have e := disintegrate (fun (_ : Fin n) (_ : Ticket) => (1:ℚ)) encode (price w v f g)
  simp only [prod_const_one,one_mul] at e
  rw [←identity]
  refine le_trans ?_ (le_trans e.le ?_)
  · apply avgMono
    intro a
    unfold Masks.ind
    split
    · exact passed a (by assumption)
    exact pos _
  apply sum_le_sum
  intro z _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod (fun i _ => freqPos encode (z i)) (fun i _ => dominates (z i))) (pos z)

def Valid (j : ℕ) (k : Fin 3) (n : ℕ) (r : Ticket) (q : ℚ) :=
  ∃ (A B X Y H : Type) (_ : Fintype A) (_ : Fintype B) (_ : Fintype X)
    (_ : Fintype Y) (_ : Fintype H) (_ : DecidableEq H) (U : X → H → ℚ)
    (V : Y → H → ℚ) (w : A → ℚ) (v : B → ℚ) (f : A → X → ℚ) (g : B → Y → ℚ)
    (encode : Ticket → X × Y),
    (∀ p,freq encode p ≤ outer U V p) ∧
    (∀ x : Fin n → X × Y,0 ≤ price w v f g x) ∧
    (∀ a : Bucket n,deepAt j k n a r → 1 ≤ price w v f g (encode ∘ a)) ∧
    combine w v (linear U f) (linear V g) n ≤ q

theorem priceAll (q : Ticket → ℚ) (h : ∀ a,Valid j k n a (q a)) :
    occurrenceCost (deepAt j) k n ≤ Load.unitCap k * avg q := by
  rw [occurrenceCost,avgTimes,Paired.swapAvg]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro a
  obtain ⟨A,B,X,Y,H,fa,fb,fx,fy,fh,dh,U,V,w,v,f,g,enc,p,pos,bound,price⟩ := h a
  exact (upper U V w v f g enc p pos bound).trans price

#print axioms priceAll
end Middle
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

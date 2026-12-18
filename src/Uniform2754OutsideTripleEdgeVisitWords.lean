import Uniform2754OutsideTripleEdgeVisitBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
open Contacts Batch Finset Uniform2754.HighSource Paths Tensor
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

abbrev RankSlot (b : Fin 11) := Fin (radix b.val)

theorem byWord (f : (b : Fin 11) → RankSlot b → ℚ) :
    (avg fun v : Vector11 => ∏ b, f b (v b)) = ∏ b, avg (f b) := by
  simp only [avg,prod_div_distrib,Fintype.prod_sum,Fintype.card_pi,Nat.cast_prod]

def wins (r : Vector11) (D : Finset ℕ) (v : Vector11) :=
  ∀ t∈D, Paths.ordinary r t ≤ Paths.ordinary v t

def contest (D : Finset ℕ) (b : Fin 11) (r v : RankSlot b) :=
  ∀ t∈D, t/4=b.val → digitAt b.val r t ≤ digitAt b.val v t

def digitPrice (D : Finset ℕ) (b : Fin 11) (r : RankSlot b) := probability (contest D b r)

theorem winRate (D : Finset ℕ) (r : Vector11) :
    probability (wins r D) = ∏ b, digitPrice D b (r b) := by
  have h (v : Vector11) : wins r D v ↔ ∀ b, contest D b (r b) (v b) := by
    constructor
    · intro w b t ht e
      rw [←ordinaryAt r t b e,←ordinaryAt v t b e]
      exact w t ht
    intro w t ht
    by_cases h : t/4<11
    · let b : Fin 11 := ⟨t/4,h⟩
      rw [ordinaryAt r t b rfl,ordinaryAt v t b rfl]
      exact w b t ht rfl
    simp [Paths.ordinary,h]
  unfold digitPrice probability
  simp only [h,Masks.allProduct]
  exact byWord (fun b y => Masks.ind (contest D b (r b) y))

def pooled (n : ℕ) (D : Fin n → Finset ℕ) (b : Fin 11) :=
  avg fun r : RankSlot b => ∏ i,digitPrice (D i) b r

theorem pool (n : ℕ) (D : Fin n → Finset ℕ) :
    (avg fun r : Vector11 => ∏ i, probability (wins r (D i))) = ∏ b, pooled n D b := by
  simp only [winRate]
  have u (r : Vector11) : (∏ i, ∏ b, digitPrice (D i) b (r b)) =
      ∏ b, ∏ i, digitPrice (D i) b (r b) := by rw [prod_comm]
  simp_rw [u]
  exact byWord (fun b y => ∏ i,digitPrice (D i) b y)

theorem byCharge (k : Fin 3) (n : ℕ) (L : Fin n → Trace) (D : Fin n → Finset ℕ) :
    (avg fun r : Vector11 => ∏ i,charge k (L i) (wins r (D i))) =
      (∏ i, inflation (L i) * routeFee k (L i)) * ∏ b, pooled n D b := by
  simp only [charge,prod_mul_distrib,avgTimes,pool]

#print axioms byCharge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits

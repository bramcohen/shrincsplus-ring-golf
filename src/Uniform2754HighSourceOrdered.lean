import Uniform2754HighSourceInitial
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
variable (k : Fin 3) {n : ℕ}

def targetMean (n j : ℕ) :=
  ((∑ i ∈ range 8, topHist i * fixedNum k n j i : ℕ) : ℚ) /
      (255 * ((Event.width k:ℚ)*510)^n)

def marked (S : Finset (Fin n)) :=
  avg (fun x : Ticket => avg (fun a : Bucket n =>
      Masks.ind (directMiss k a x) * ∏ i, weight k S x i (a i)))

theorem markedMean (S : Finset (Fin n)) : marked k S = targetMean k n S.card := by
  have : Nonempty (Fin (Event.width k)) := ⟨⟨0,(Event.limits k).1⟩⟩
  simp only [marked,fixedAverage]
  rw [ticketAxes k (fun _ _ d => (fixedNum k n S.card d:ℚ) / ((Event.width k:ℚ)*510)^n)]
  simp only [avgConst]
  rw [targetMean,←digitSum,← Fin.sum_univ_eq_sum_range,avg,Fintype.card_fin,
    ←sum_div,Nat.cast_sum]
  push_cast
  ring

def ordered (n j : ℕ) (g : ℚ) :=
  (j.factorial:ℚ) * (∑ S ∈ (univ : Finset (Fin n)).powersetCard j, marked k S) * (g/2048)^j

theorem orderedEq (n j : ℕ) (g : ℚ) :
    ordered k n j g = initialRate topHist 8 (Event.width k) n j g := by
  have e : (∑ S ∈ (univ : Finset (Fin n)).powersetCard j, marked k S) =
      (n.choose j:ℚ) * targetMean k n j := by
    have t : ∀ S ∈ (univ : Finset (Fin n)).powersetCard j, marked k S = targetMean k n j := by
      intro S h
      rw [markedMean,(mem_powersetCard.mp h).2]
    rw [sum_congr rfl t,sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]
  rw [ordered,e,initialRate,initialClosed,topTotal,targetMean,Nat.descFactorial_eq_factorial_mul_choose]
  simp only [fixedNum,mul_assoc,show (2:ℕ)*255=510 from rfl,Nat.cast_mul,Nat.cast_ofNat,
    show (2:ℚ)*Event.width k*255=Event.width k*510 by ring]
  ring
#print axioms orderedEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

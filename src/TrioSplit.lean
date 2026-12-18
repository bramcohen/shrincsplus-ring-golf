import TrioFee
namespace Short2755.Primary.TrioCross
open Shared Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset RootIndividual
open Trio (chosen meanNN squareNN)
open Grid.Join.CoverageSplit.Ledger.Terminal.Cert (exactMean)
open RootSize (second)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

def coin (h : ℕ) (f : ℕ → ℕ → ℚ) :=
    (∑ n ∈ range (h+1), (h.choose n:ℚ)*f n (h-n))/2^h

theorem coinMean (h : ℕ) (f : ℕ → ℕ → ℚ) :
    umean (Finset (Fin h)) (fun E => f E.card (h-E.card)) = coin h f := by
  unfold umean coin
  rw [←powerset_univ, sum_powerset_apply_card (fun n => f n (h-n))]
  simp [Fintype.card_finset,nsmul_eq_mul]

def feeProduct (z : ℚ) (k l : ℕ) :=
    chosen (exactMean k) (second k) z * chosen (exactMean l) (second l) z *
    (exactMean k * exactMean l) / (4*d .equal)

def oneSide (z : ℚ) (k l : ℕ) :=
    Trio.cost (exactMean l) (second l) z * (exactMean k * exactMean l / second l)

theorem oneSideBound {z : ℚ} {k l : ℕ} (hz : 0 ≤ z) (hl : 0 < second l) :
    feeProduct z k l ≤ oneSide z k l := by
  have h := pay (meanNN l) hl.le hz (Trio.feasible (meanNN k) (squareNN k) hz).2
  apply le_trans _ (mul_le_mul_of_nonneg_right h (div_nonneg (mul_nonneg (meanNN k) (meanNN l)) hl.le))
  have hd := (repricing .equal).1
  unfold feeProduct
  exact le_of_eq (by field_simp)

def paired (z : ℚ) (k l : ℕ) :=
    if k=0 ∨ l=0 then 0 else if k≤l then oneSide z k l else oneSide z l k

theorem groupedBound {z : ℚ} (hz : 0 ≤ z) (h : ℕ) (hh : h ≤ 18) :
    umean (Finset (Fin h)) (fun E => feeProduct z E.card (h-E.card)) ≤ coin h (paired z) := by
  have pos : ∀ n : Fin 19, n.val ≠ 0 → 0 < second n.val := by decide +kernel
  rw [←coinMean]
  apply umean_mono
  intro E
  have he := E.card_le_univ
  rw [Fintype.card_fin] at he
  unfold paired
  split
  next h0 =>
    have zero : exactMean 0 = 0 := by decide +kernel
    rcases h0 with e|e <;> simp only [feeProduct,e,zero,mul_zero,zero_mul,zero_div,le_refl]
  next h0 =>
    split
    · exact oneSideBound hz (pos ⟨_,by omega⟩ (by simp; omega))
    · rw [show feeProduct z E.card (h-E.card) = feeProduct z (h-E.card) E.card by unfold feeProduct; ring]
      exact oneSideBound hz (pos ⟨E.card,by omega⟩ (by change E.card ≠ 0; omega))
#print axioms groupedBound
end
end Short2755.Primary.TrioCross

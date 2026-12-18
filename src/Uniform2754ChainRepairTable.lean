import Uniform2754ChainRepairFactor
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
variable {A T : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {q z : ℕ}
    {Y : Wide.Repair.Offer (Fin n)} {c : Fin n → Credit} {E : ℕ → ℕ → ℚ}

def terminalFee (T K : Finset (Fin n)) (E : ℕ → ℕ → ℚ) :=
  if K⊆T then E K.card (T.card-K.card) else 0

theorem terminalFeeLow (k : correct n E) (T K : Finset (Fin n)) : 0≤terminalFee T K E := by
  have sub : K.card≤n := by simpa using card_le_univ K
  have small : T.card≤n := by simpa using card_le_univ T
  unfold terminalFee
  split
  · exact (k _ _ (by omega)).2
  exact le_rfl

def endsHere (q z : ℕ) (E : ℕ → ℕ → ℚ) (p : Roles n) (v : DrawRanks n)
    (K : Option (Finset (Fin n))) :=
  ∑ r∈(menu q z 32 v p.D p.ys.2).filter (fun r => ∀ k,K=some k → k=first r),
    floorCost 32 p.ys.2 r p.T * terminalFee p.T (final r) E

theorem endsNN (k : correct n E) (p : Roles n) (v : DrawRanks n)
    (K : Option (Finset (Fin n))) : 0≤endsHere q z E p v K :=
  sum_nonneg fun _ _ => mul_nonneg (costLow _ _ _ _) (terminalFeeLow k _ _)

def rest (p : Roles n) := p.T ∪ (p.D ∪ marksOf p.ys.2)

theorem row32Cap (k : correct n E) (p : Roles n) (v : DrawRanks n)
    (K : Option (Finset (Fin n))) (h : ∀ i,(c i).clean) :
    row32 q z E p v c K ≤ pastCost c (rest p) * endsHere q z E p v K := by
  unfold row32 endsHere
  rw [mul_sum]
  apply sum_le_sum
  intro r a
  have f := costTransfer (Y:=p.ys.2) (T:=p.T) 32 (mem_filter.mp (mem_filter.mp a).1).1 h
  rw [←mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right f (terminalFeeLow k p.T (final r)))
  simp only [endPayment,pastCost,terminalFee]
  split <;> simp

def ordinaryCharge (q z B : ℕ) (E : ℕ → ℕ → ℚ) (p : Roles n) (v : DrawRanks n) :=
  if B=28 then ∑ r∈menu q z 28 v p.A p.ys.1,
    floorCost 28 p.ys.1 r (rest p) * endsHere q z E p v (some (final r))
  else if p.A=∅ ∧ p.ys.1=[] then endsHere q z E p v none else 0

theorem ordinaryCap (k : correct n E) (p : Roles n) (v : DrawRanks n) :
    rowCharge q z B E p v ≤ (2^46:ℚ)^n * ordinaryCharge q z B E p v := by
  unfold rowCharge ordinaryCharge
  split
  · simp only [reduceCtorEq,IsEmpty.forall_iff,implies_true,filter_true]
    rw [mul_sum]
    refine sum_le_sum fun r a => ?_
    refine le_trans (row32Cap k _ _ _ (fun i => Credit.cleanMove Credit.cleanFresh _ _ _)) ?_
    have f := costTransfer (Y:=p.ys.1) (T:=rest p) 28 (mem_filter.mp a).1
      (c:=blankBill n) (fun _ => Credit.cleanFresh)
    rw [blankCost] at f
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right f (endsNN k _ _ _)
  split
  · have f := row32Cap (q:=q) (z:=z) (c:=blankBill n) k p v none (fun _ => Credit.cleanFresh)
    rwa [blankCost] at f
  rw [mul_zero]
#print axioms ordinaryCap
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


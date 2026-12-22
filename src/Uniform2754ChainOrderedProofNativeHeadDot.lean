import Uniform2754ChainOrderedProofNativeReversePay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
open Contacts Paths Finset Batch Ending
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 12000
set_option Elab.async false
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

abbrev Heads := ℕ → Bool → ℕ → Bool → ℕ

def vec (A : RateTable 28) (e s : ℕ) :=
  ∑ o, if h : s<29 then A e 0 o ⟨s,h⟩ else 0

def headAt (X : Library 28) : Heads := fun k i e wide =>
  let F := fun _ : ℕ => vec (X k i) e
  if wide then _root_.Alias29.PairLite.rows 768 (k+e+1) F 1
  else _root_.Alias29.PairLite.sumRows 1 (k+e+1) F

variable {n : ℕ} {p : Fin 44} {H : Caps n p} {P : Pool H}

theorem scalarFee (X : Library 28) (c k : ℕ) (i : Bool) (e r cap : ℕ) (J : TailTable)
    (h : k+e≤28) (g : cap≤k+e) :
    Brief.fee (Census.blend cap J (chargePool P r)) X c k i e 0 =
      ∑ s ∈ range (k+e+1),vec (X k i) e s * chargePool P r false (k+e) s := by
  simp only [Brief.fee,lt_self_iff_false,false_and,and_false,if_false,Nat.add_zero,
    min_eq_right (by omega : k+e+1≤29)]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [vec,sum_mul]
  apply sum_congr rfl
  intro o _
  have sz : s<29 := by have := mem_range.mp hs;omega
  simp only [Brief.slot,dif_pos sz,Nat.add_zero,Census.blend,if_neg (not_lt_of_ge g)]
  split
  · next hz => rw [hz,zero_mul]
  rfl

def headFee (C : Reverse P) (X : Library 28) (T : Heads) (c k : ℕ) (i : Bool)
    (r cap : ℕ) (J : TailTable) (e l : ℕ) :=
  if l=0 ∧ k+e≤n ∧ n≤28 ∧ cap≤k+e ∧ T k i e false * maxWeight C (k+e) r < 2^768 then
    ((T k i e true * lead C (k+e) r) >>> (768*(k+e))) % (2^768)
  else Brief.fee (Census.blend cap J (chargePool P r)) X c k i e l

theorem headFeeEq (C : Reverse P) (X : Library 28) (c k : ℕ) (i : Bool)
    (r cap : ℕ) (J : TailTable) :
    headFee C X (headAt X) c k i r cap J = Brief.fee (Census.blend cap J (chargePool P r)) X c k i := by
  funext e l
  unfold headFee
  split
  · next h =>
    obtain ⟨rfl,hn,h28,hc,hcarry⟩ := h
    have hold := lt_of_le_of_lt (Nat.mul_le_mul_left _ (maxWeightLE C (k+e) r hn)) hcarry
    have pay := _root_.Alias29.PairLite.dotEq 768 1 (k+e+1)
      (fun _ => vec (X k i) e) (chargePool P r false (k+e)) 0 (by decide)
    simp only [headAt,Bool.false_eq_true,if_false] at hold
    rw [scalarFee X c k i e r cap J (by omega) hc,←pay,_root_.Alias29.PairLite.dot,if_pos hold,
      leadEq C _ _ hn]
    simp only [headAt,if_true,_root_.Alias29.PairLite.vec,mul_zero,zero_add,Nat.add_sub_cancel]
  rfl
#print axioms headFeeEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract

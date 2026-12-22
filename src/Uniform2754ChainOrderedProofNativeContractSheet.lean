import Uniform2754ChainOrderedProofNativeContract
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
open Contacts Paths Finset Batch Ending
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open _root_.Alias29.Radix

def rates (A : RateTable 28) (d : ℕ) (o : Bool) (e s : ℕ) :=
  if h : s<29 then A e (d-e) o ⟨s,h⟩ else 0

def shell (b n k d : ℕ) (J : TailTable) (A : RateTable 28) (w : ℕ → ℕ) :=
  (16*radix b)^(n-(k+d)) * ∑ o, fee (min 29 (k+d+1)) d w (rates A d o) (J o (k+d))

theorem shellEq (b n k d c : ℕ) (hc : 1<c) (i : Bool) (J : TailTable) (X : Library 28) (w : ℕ → ℕ) :
    shell b n k d J (X k i) w =
      ∑ e ∈ range (d+1), w e * Packed.bump b n k (Brief.fee J X c k i) e (d-e) := by
  simp only [shell,feeEq]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun e he => ?_
  have ed := Nat.le_of_lt_succ (mem_range.mp he)
  have h : k+e+(d-e)=k+d := by omega
  simp only [Packed.bump,Brief.fee,not_le.mpr hc,false_and,if_false,h,←mul_sum]
  rw [mul_left_comm]
  congr 2
  refine sum_congr rfl fun o _ => ?_
  refine sum_congr rfl fun s hs => ?_
  have t : s<29 := by simp at hs;omega
  simp only [rates,Brief.slot,dif_pos t,h]
  split
  · next z => rw [z,zero_mul]
  rfl

def cost (u b n c k : ℕ) (i : Bool) (L : List Packed.Pair) (J : TailTable) (X : Library 28) :=
  if 1<c ∧ L.length≤n ∧ 0<den u b then
    let R := Packed.base L
    let Z := Packed.packed L n
    ∑ d ∈ range (L.length+1),
      den u b^(n-d)*shell b n k d J (X k i) (fun e => unpack R Z (Kernel.slot n d e))
  else Brief.charge u b n c k i L J X

theorem costEq (u b n c k : ℕ) (i : Bool) (L : List Packed.Pair) (J : TailTable) (X : Library 28) :
    cost u b n c k i L J X=Brief.charge u b n c k i L J X := by
  unfold cost
  split
  · next h =>
    let G := Packed.bump b n k (Brief.fee J X c k i)
    let H := fun e l => if e+l<L.length+1 then G e l else 0
    have eq := Brief.equalAmount L n (den u b) h.2.2 h.2.1 G H (by
      intro e l ht
      exact (if_pos (Nat.lt_succ_of_le ht)).symm)
    have full : Brief.charge u b n c k i L J X =
        Packed.amount n (den u b) (Packed.base L) (Packed.packed L n) G := by
      simp only [Brief.charge,Packed.amount,Kernel.unpackAt,G]
      apply sum_congr rfl
      intro a _
      split
      · next z => rw [z,zero_mul]
      rfl
    rw [full,eq]
    unfold H
    rw [gradeCut,min_eq_right (by omega)]
    refine sum_congr rfl fun d _ => ?_
    rw [shellEq b n k d c h.1 i J X]
    rfl
  rfl

def view (p : Fin 44) (b : Fin 11) (c u n : ℕ) (L : Library 28) : Sheet where
  kept := fun i w => cost u b.val n c w.k i (Packed.detail u b.val n w)
    (Invoice.ready n p n w) L
  other := fun i k r => cost u b.val n c k i (Packed.pool u b.val n k r)
    (Invoice.readyPool n p n r) L

theorem viewEq (p : Fin 44) (b : Fin 11) (c u n : ℕ) {L : Library 28}
    (hc : c<4) (ok : L=sliced c) : view p b c u n L = Census.readySheet p b c u n := by
  rw [←Brief.viewEq p b c u n hc ok]
  simp only [view,Brief.view,costEq]
#print axioms viewEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract

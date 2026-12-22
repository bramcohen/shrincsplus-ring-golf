import Uniform2754ChainOrderedProofNativeBrief
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Brief
open Contacts Paths Finset Batch Ending
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

theorem equalAmount (L : List Packed.Pair) (n D : ℕ) (h : 0<D) (sz : L.length≤n)
    (G H : ℕ → ℕ → ℕ) (same : ∀ a t, a+t≤L.length → G a t=H a t) :
    Packed.amount n D (Packed.base L) (Packed.packed L n) G =
      Packed.amount n D (Packed.base L) (Packed.packed L n) H := by
  let F := fun a t => (G a t:ℚ)/1
  have e1 := Packed.scheduleNat L n D 1 h sz F G (by intro a t _;simp [F])
  have e2 := Packed.scheduleNat L n D 1 h sz F H (by intro a t z;simp [F,same a t z])
  have eq := e1.symm.trans e2
  simp only [Nat.cast_one,div_one] at eq
  have ep : (0:ℚ)<D^n := by positivity
  have v := (div_left_inj' ep.ne').mp eq
  exact_mod_cast v

def narrow (u b n c k : ℕ) (i : Bool) (L : List Packed.Pair) (J : TailTable) (X : Library 28) :=
  if c≤1 ∧ k+L.length≤n ∧ n≤28 ∧ 0<den u b then
    let R := Packed.base L
    let Z := Packed.packed L n
    ∑ a ∈ range (n+1),
      let z := Z/R^a%R
      if z=0 then 0 else z * (den u b^(n-a) * Packed.bump b n k (fee J X c k i) a 0)
  else charge u b n c k i L J X

theorem narrowEq (u b n c k : ℕ) (i : Bool) (L : List Packed.Pair) (J : TailTable) :
    narrow u b n c k i L J (sliced c)=charge u b n c k i L J (sliced c) := by
  unfold narrow
  split
  · next h =>
    let G := Packed.bump b n k (fee J (sliced c) c k i)
    let H := fun a t => if t=0 then G a t else 0
    have eq := equalAmount L n (den u b) h.2.2.2 (by omega) G H (by
      intro a t ht
      unfold H
      split
      · rfl
      · simp only [G,Packed.bump,fee,if_pos (show c≤1 ∧ 0<t ∧ k+a+t≤28 by omega),mul_zero])
    have full : charge u b n c k i L J (sliced c) =
        Packed.amount n (den u b) (Packed.base L) (Packed.packed L n) G := by
      simp only [charge,Packed.amount,Kernel.unpackAt,G]
      apply sum_congr rfl
      intro a _
      split
      · next z => rw [z,zero_mul]
      rfl
    rw [full,eq,Packed.amount]
    rw [←Finset.sum_subset (s₁:=range (n+1)) (range_mono
       (show n+1≤(n+1)^2 by nlinarith)) (by
         intro a _ hnot
         have nz : a/(n+1) ≠ 0 := by
           have t := Nat.div_pos (show n+1 ≤ a by simp at hnot;omega) (by omega)
           omega
         simp [H,nz])]
    apply sum_congr rfl
    intro a ha
    have z := mem_range.mp ha
    simp only [Nat.mod_eq_of_lt z,Nat.div_eq_of_lt z,add_zero,Kernel.unpackAt,H,if_true,G,
      if_pos (show a≤n by omega)]
    split
    · next h0 => rw [h0,zero_mul]
    rfl
  rfl

def fast (p : Fin 44) (b : Fin 11) (c u n : ℕ) (L : Library 28) : Sheet where
  kept := fun i w => narrow u b.val n c w.k i (Packed.detail u b.val n w)
    (Invoice.ready n p n w) L
  other := fun i k r => narrow u b.val n c k i (Packed.pool u b.val n k r)
    (Invoice.readyPool n p n r) L

theorem fastEq (p : Fin 44) (b : Fin 11) (c u n : ℕ) {L : Library 28}
    (hc : c<4) (ok : L=sliced c) : fast p b c u n L = Census.readySheet p b c u n := by
  rw [←viewEq p b c u n hc ok]
  simp only [fast,view,ok,narrowEq]
#print axioms fastEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Brief

import Uniform2754ChainPrefixProofReady
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000
open Ending
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

def dot (J : TailTable) (A : RateTable 28) (k e l : ℕ) :=
  ∑ o, ∑ t : Fin 29, let h := A e l o t
    if h=0 then 0 else h*J o (k+e+l) t.val

theorem dotEq (J : TailTable) (A : RateTable 28) (k : ℕ) :
    dot J A k = contracted J A k := by
  funext e l
  refine sum_congr rfl fun o _ => sum_congr rfl fun t _ => ?_
  dsimp only
  by_cases h : A e l o t=0 <;> simp [h]

def toll (u b n k : ℕ) (L : List Packed.Pair) (J : TailTable) (A : RateTable 28) :=
  let R := Packed.base L
  let Z := Packed.packed L n
  ∑ i∈range ((n+1)^2),
    let a := i%(n+1)
    let t := i/(n+1)
    let z := Z/R^i%R
    if z=0 then 0 else z * (if a+t ≤ n then
      den u b^(n-(a+t))*Packed.bump b n k (dot J A k) a t else 0)

theorem tollEq (u b n k : ℕ) (L : List Packed.Pair) (J : TailTable) (A : RateTable 28) :
    toll u b n k L J A = Packed.branch u b n k L (contracted J A k) := by
  simp only [toll,Packed.branch,Packed.amount,Census.Packed.fieldDiv,dotEq]
  apply sum_congr rfl
  intro i _
  split
  · next h => rw [h,zero_mul]
  · rfl

def skim (p : Fin 44) (b : Fin 11) (c u n : ℕ) : Sheet where
  kept := fun i w => toll u b.val n w.k (Packed.detail u b.val n w)
    (Invoice.ready n p n w) (sliced c w.k i)
  other := fun i k r => toll u b.val n k (Packed.pool u b.val n k r)
    (Invoice.readyPool n p n r) (sliced c k i)

theorem skimEq (p : Fin 44) (b : Fin 11) (c u n : ℕ) :
    skim p b c u n = Census.readySheet p b c u n := by
  simp only [skim,tollEq,Census.readySheet,lastSheet,page]

#print axioms skimEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel

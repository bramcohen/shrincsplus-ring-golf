import Uniform2754ChainOrderedProofNativeSparsePage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
open Ending
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

def itemAt (u b n k : ℕ) (L : List Packed.Pair) (J : TailTable) (A : RateTable 28) (v : ℕ) :=
  let R := Packed.base L
  let Z := Packed.packed L n
  let a := v%(n+1)
  let t := v/(n+1)
  let z := Z/R^v%R
  if z=0 then 0 else z * (if a+t ≤ n then
    den u b^(n-(a+t))*Packed.bump b n k (dot J A k) a t else 0)

def pageAt (p : Fin 44) (b : Fin 11) (c u n : ℕ) (v : ℕ) : Sheet where
  kept := fun i w => itemAt u b.val n w.k (Packed.detail u b.val n w)
    (Invoice.ready n p n w) (sliced c w.k i) v
  other := fun i k r => itemAt u b.val n k (Packed.pool u b.val n k r)
    (Invoice.readyPool n p n r) (sliced c k i) v

def here (S : Sheet) (i : Bool) (w : Window) (r : ℕ) (pool : Bool) :=
  if pool then S.other i w.k r else S.kept i w

theorem settle (p : Fin 44) (b : Fin 11) (c u n : ℕ) (i : Bool) (w : Window)
    (r : ℕ) (pool : Bool) (data : ℕ → ℕ)
    (h : ∀ v∈range ((n+1)^2),here (pageAt p b c u n v) i w r pool=data v) :
    here (Census.readySheet p b c u n) i w r pool=∑ v∈range ((n+1)^2),data v := by
  rw [←skimEq,←sum_congr rfl h]
  cases pool <;> rfl
#print axioms settle
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel

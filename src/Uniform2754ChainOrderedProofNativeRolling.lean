import Uniform2754ChainOrderedProofNativeHeadRoll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
open Contacts Paths Finset Batch Ending
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option Elab.async false
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open _root_.Alias29.PairLite (seriesAcc)
variable {n : ℕ} {p : Fin 44} {H : Caps n p} {P : Pool H}

/-- Reduce repeated split sums without constructing finite sets. -/
def foldGrade (d : ℕ) (w y : ℕ → ℕ) :=
  _root_.Alias29.FastRows.acc (fun e => if w e=0 then 0 else w e * y e) (d+1)

theorem foldGradeEq (d : ℕ) (w y : ℕ → ℕ) : foldGrade d w y=weighted d w y :=
  seriesAcc _ _

def rolled (C : Reverse P) (r cap : ℕ) (A : RateTable 28) (k d : ℕ) (o : Bool)
    (w : ℕ → ℕ) (v : Bool → ℕ → ℕ) (J : TailTable) :=
  if k+d<cap then due A k d o w v (J o (k+d))
  else if k+d≤n ∧ n≤28 ∧ foldGrade d w (v false)*maxWeight C (k+d) r < 2^768 then
    ((foldGrade d w (v true) * lead C (k+d) r) >>> (768*(k+d))) % (2^768)
  else due A k d o w v (chargePool P r o (k+d))

theorem rolledEq (C : Reverse P) (r cap : ℕ) (A : RateTable 28) (k d : ℕ) (o : Bool)
    (w : ℕ → ℕ) (v : Bool → ℕ → ℕ) (J : TailTable) :
    rolled C r cap A k d o w v J = reverseGrade C r cap A k d o w v J := by
  simp only [rolled,foldGradeEq,reverseGrade,quickFee]

def runLong (C : Reverse P) (r cap u b c k : ℕ) (i : Bool) (L : List Packed.Pair) (J : TailTable)
    (X : Library 28) (G : Grid) :=
  if 1<c ∧ L.length≤n ∧ 0<den u b then
    _root_.Alias29.FastRows.acc (fun d =>
      let cost := fun o => rolled C r cap (X k i) k d o
        (fun e => extractFast L n (Kernel.slot n d e)) (G k i d o) J
      den u b^(n-d)*((16*radix b)^(n-(k+d)) * (cost true + cost false))) (L.length+1)
  else Brief.charge u b n c k i L (Census.blend cap J (chargePool P r)) X

theorem runLongEq (C : Reverse P) (r cap u b c k : ℕ) (i : Bool) (L : List Packed.Pair) (J : TailTable)
    (X : Library 28) (G : Grid) :
    runLong C r cap u b c k i L J X G=reverseTotal C r cap u b c k i L J X G := by
  simp only [runLong,seriesAcc,rolledEq,reverseTotal,Fintype.sum_bool]

def rollSheet (C : Reverse P) (d : ℕ) (b : Fin 11) (c u : ℕ) (X : Library 28) (G : Grid) : Sheet where
  kept := fun i w => force w.k fun k => force (w.x+w.y+w.z) fun r =>
    runLong C r d u b.val c k i (Packed.detail u b.val n w) (lookup H w) X G
  other := fun i k r => force k fun k => force r fun r =>
    runLong C r 0 u b.val c k i (Packed.pool u b.val n k r) (chargePool P r) X G

theorem rollSheetEq (C : Reverse P) (d : ℕ) (b : Fin 11) (c u : ℕ) {X : Library 28} {G : Grid}
    (hc : c<4) (ok : X=sliced c) (eg : G=sheet X) :
    rollSheet C d b c u X G=Census.selectedSheet d p b c u n := by
  rw [←reverseSheetEq C d b c u hc ok eg]
  simp only [rollSheet,forceEq,runLongEq,reverseSheet]
#print axioms rollSheetEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract

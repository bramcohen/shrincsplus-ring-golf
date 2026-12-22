import Uniform2754ChainOrderedProofNativeAfterSheet
import Uniform2754ChainOrderedProofNativeTailDot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
open Contacts Paths Finset Batch Ending
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open _root_.Alias29.Radix

/-- Packed dot product with a variable reverse-column stride. -/
def jointFee (A : RateTable 28) (k d : ℕ) (o : Bool) (w : ℕ → ℕ)
    (v : Bool → ℕ → ℕ) (y : ℕ → ℕ) :=
  let h := min 29 (k+d+1)
  cross 768 h d w (rates A d o) y (weighted d w (v false)) (weighted d w (v true))
    (_root_.Alias29.FastRows.acc y h) (_root_.Alias29.PairLite.forward 768 y h)

theorem jointFeeEq (X : Library 28) (k d : ℕ) (i o : Bool) (w : ℕ → ℕ) (y : ℕ → ℕ) :
    jointFee (X k i) k d o w (sheet X k i d o) y =
      due (X k i) k d o w (sheet X k i d o) y := by
  rw [dueEq,feeEq]
  exact crossEq 768 _ d w (rates (X k i) d o) y

def atGrade (cap : ℕ) (A : RateTable 28) (k d : ℕ) (o : Bool) (w : ℕ → ℕ)
    (v : Bool → ℕ → ℕ) (y : ℕ → ℕ) :=
  if k+d<cap then due A k d o w v y else jointFee A k d o w v y

theorem atGradeEq (cap : ℕ) (X : Library 28) (k d : ℕ) (i o : Bool) (w : ℕ → ℕ) (y : ℕ → ℕ) :
    atGrade cap (X k i) k d o w (sheet X k i d o) y =
      due (X k i) k d o w (sheet X k i d o) y := by
  simp only [atGrade,jointFeeEq,ite_self]

def total (cap u b n c k : ℕ) (i : Bool) (L : List Packed.Pair) (J : TailTable)
    (X : Library 28) (G : Grid) :=
  if 1<c ∧ L.length≤n ∧ 0<den u b then
    let R := Packed.base L
    let Z := Packed.packed L n
    ∑ d ∈ range (L.length+1),
      den u b^(n-d)*((16*radix b)^(n-(k+d)) *
        ∑ o, atGrade cap (X k i) k d o (fun e => unpack R Z (Kernel.slot n d e))
          (G k i d o) (J o (k+d)))
  else Brief.charge u b n c k i L J X

theorem totalEq (cap u b n c k : ℕ) (i : Bool) (L : List Packed.Pair) (J : TailTable)
    (X : Library 28) :
    total cap u b n c k i L J X (sheet X)=spent u b n c k i L J X (sheet X) := by
  simp only [total,atGradeEq,spent]

variable {n : ℕ} {p : Fin 44} {H : Caps n p}

def joinSheet (P : Pool H) (d : ℕ) (b : Fin 11) (c u : ℕ) (X : Library 28) (G : Grid) : Sheet where
  kept := fun i w => total d u b.val n c w.k i (Packed.detail u b.val n w) (pricing P d w) X G
  other := fun i k r => total 0 u b.val n c k i (Packed.pool u b.val n k r) (chargePool P r) X G

theorem joinSheetEq (P : Pool H) (d : ℕ) (b : Fin 11) (c u : ℕ) {X : Library 28} {G : Grid}
    (hc : c<4) (ok : X=sliced c) (eg : G=sheet X) :
    joinSheet P d b c u X G=Census.selectedSheet d p b c u n := by
  rw [←longEq P d b c u hc ok eg,eg]
  simp only [joinSheet,long,totalEq]
#print axioms joinSheetEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
